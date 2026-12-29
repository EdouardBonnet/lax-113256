import Lean

/-!
Lax checks statements and matching proofs in separate packages. For
an additional check, give each closed proof a fresh name and submit
its proof term to Lean's kernel with the original statement as its
type. Helper declarations can depend on a proof in both their type
and their value, for example when a structure contains a proof field.
Redirect these references to checked declarations. No declaration of
the imported packages is modified.
-/
open Lean
namespace CheckClosure

abbrev Index := Std.HashMap Name Name

def readOutput (path : String) : IO Index := do
  let data ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let ps ← IO.ofExcept <| (data.getObjVal? "proofs").bind Json.getArr?
  let mut result := ({} : Index)
  for p in ps do
    let stmt ← IO.ofExcept <| (p.getObjVal? "conclusion").bind Json.getStr?
    let proof ← IO.ofExcept <| (p.getObjVal? "id").bind Json.getStr?
    if result.contains stmt.toName then
      throw <| IO.userError s!"duplicate proof for {stmt} in {path}"
    result := result.insert stmt.toName proof.toName
  return result

structure Cache where
  names : Index := {}
  visiting : NameSet := {}
  count : Nat := 0

def updateNames (cache : Cache) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => do
      let fresh ← cache.names[n]?
      if n == fresh then none else some (.const fresh us)
    | _ => none

def relevant (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let root := (env.header.moduleNames[i.toNat]!).getRoot
  return [`Lax113256Proofs, `Lax641446Proofs, `Lax920634Proofs].contains root

partial def close (table : Index) (n : Name) : StateT Cache CoreM Name := do
  if let some out := (← get).names[n]? then return out
  let env ← getEnv
  if !table.contains n && !relevant env n then return n
  if (← get).visiting.contains n then throwError "circular proof dependency at {n}"
  let some info := env.find? n | throwError "unknown declaration {n}"
  modify fun s => {s with visiting := s.visiting.insert n}
  let fresh := `Assembled ++ n
  let mut result := n
  if let some proof := table[n]? then
    unless info.isAxiom do throwError "expected statement {n}"
    let checked ← close table proof
    let term := mkConst checked (info.levelParams.map mkLevelParam)
    addDecl (.thmDecl {name := fresh, type := info.type, levelParams := info.levelParams, value := term})
    result := fresh
  else if let some v := info.value? (allowOpaque := true) then
    let mut changed := false
    for c in info.type.getUsedConstantsAsSet do
      let d ← close table c
      if d != c then changed := true
    for c in v.getUsedConstantsAsSet do
      let d ← close table c
      if d != c then changed := true
    if changed then
      let type := updateNames (← get) info.type
      let term := updateNames (← get) v
      match info with
      | .thmInfo t => addDecl (.thmDecl {t with name := fresh, type, value := term, all := [fresh]})
      | .defnInfo t => addDecl (.defnDecl {t with name := fresh, type, value := term, all := [fresh]})
      | .opaqueInfo t => addDecl (.opaqueDecl {t with name := fresh, type, value := term, all := [fresh]})
      | _ => throwError "unexpected dependency at {n}"
      result := fresh
  modify fun s => { names := s.names.insert n result, visiting := s.visiting.erase n,
                    count := s.count + (if n == result then 0 else 1) }
  return result

def check (paths : List String) (imports : List (Name × Name)) (goals : List Name) : CoreM Unit := do
  let mut table : Index := Std.HashMap.ofList imports
  for path in paths do
    table := table.union (← readOutput path)
  let mut cache : Cache := {}
  for goal in goals do
    unless table.contains goal do throwError "missing proof for {goal}"
    let (result, cache') ← (close table goal).run cache
    cache := cache'
    let axioms ← collectAxioms result
    for ax in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{goal} still uses {ax}"
    logInfo m!"{result} uses {axioms}"
  logInfo m!"Assembled {cache.count} declarations"
end CheckClosure
