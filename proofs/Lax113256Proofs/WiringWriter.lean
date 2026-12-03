import Lax113256Proofs.WiredAdjacency
import Lax113256Proofs.EncodedPrograms
import Lax323828Proofs.RegisteredBridge.GraphAlgorithm

namespace Lax113256Proofs.WiringWriter

open Lax641446.GapReduction Lax113256.PortExpanders Lax113256.WidthInstances Lax113256.Hierarchies Lax113256.CubicWiring
open Lax113256Proofs.WiredAdjacency Lax113256Proofs.ThresholdArithmetic Lax113256Proofs.CapacityEncoding
open Lax113256Proofs.BitBlocks Lax113256Proofs.WiringMatrix Lax113256Proofs.PortPairs Lax113256Proofs.PortIndex
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity Lax323828Proofs.RegisteredBridge
noncomputable section
open scoped Classical

private def square (n : ℕ) (p : ℕ → ℕ → Prop) := (List.range n).flatMap fun i => (List.range n).map fun j => decide (p i j)

private theorem square_fp {n : Word → ℕ} {p : Word → ℕ → ℕ → Prop} (hn : UnaryFn n)
    (hp : FPPred fun t => p (pairFst (pairFst t)) (pairSnd (pairFst t)).length (pairSnd t).length) :
    (fun z => square (n z) (p z)) ∈ FP := by
  let row (t : Word) := (List.range (n (pairFst t))).map fun j => decide (p (pairFst t) (pairSnd t).length j)
  have hr : row ∈ FP := indicator_fp (p := fun t j => p (pairFst t) (pairSnd t).length j) (hn.comp pairFst_mem_FP) hp
  apply mem_FP_of_eq (flatMap_range_mem_FP hr hn.mem_FP)
  intro z; simp [square,row]

private theorem square_eq {n : ℕ} (p : ℕ → ℕ → Prop) (G : SimpleGraph (Fin n))
    (hp : ∀ (i j : Fin n), p i j ↔ G.Adj i j) :
    square n p = (List.finRange n).flatMap (fun i => (List.finRange n).map fun j => decide (G.Adj i j)) := by
  apply flatMap_range_finRange
  intro i hi
  rw [List.map_eq_flatMap,List.map_eq_flatMap]
  apply flatMap_range_finRange
  intro j hj
  rw [hp ⟨i,hi⟩ ⟨j,hj⟩]

private def cell (B : ℕ) (m z : Word) (u v : ℕ) :=
  let ℓ := graphOrder z
  edge B m z (u/ℓ) (u%ℓ) (v/ℓ) (v%ℓ)

def write (B c : ℕ) (m z : Word) := encodeNat (graphOrder m*graphOrder z) ++
  square (graphOrder m*graphOrder z) (cell B m z) ++ encodeNat (40002*(2+2*c)*(graphOrder m)^2+1)

private theorem nat_fp {n : Word → ℕ} (hn : UnaryFn n) : (fun t => encodeNat (n t)) ∈ FP := by
  simpa only [encodeNat,encodeNat_bits] using output_block_fp (bits_mem_FP hn)

theorem write_fp (B c : ℕ) {m z : Word → Word} (hm : m ∈ FP) (hz : z ∈ FP) : (fun t => write B c (m t) (z t)) ∈ FP := by
  have n := graphOrder_fp.comp hm
  have ℓ := graphOrder_fp.comp hz
  have both := n.mul ℓ
  have table : (fun t => square (graphOrder (m t)*graphOrder (z t)) (cell B (m t) (z t))) ∈ FP := by
    apply square_fp (p := fun t => cell B (m t) (z t)) both
    have src := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
    have len := (graphOrder_fp.comp hz).comp src
    have u := UnaryFn.index.lift
    have v := UnaryFn.index
    exact edge_fp B (mem_FP_comp src hm) (mem_FP_comp src hz) (u.div len) (u.mod len) (v.div len) (v.mod len)
  have threshold := ((UnaryFn.const (40002*(2+2*c))).mul (n.mul n)).add (UnaryFn.const 1)
  simpa only [write,pow_two] using Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (nat_fp both) table) (nat_fp threshold)

theorem write_spec (B c A : ℕ) (M : Multigraph) (bound : M.edgeCount ≤ (B : ℚ)*(M.n : ℚ)^2)
    (J : Gadget) (P : Pairs J) (agree : ColorsAgree P) (mono : StrictMono P.L)
    (enough : request M+2 ≤ P.count) (size : J.n ≤ c*request M)
    (degrees : ∀ v, (J.graph.neighborSet v).ncard=2 ∨ (J.graph.neighborSet v).ncard=3)
    (expand : ∀ S : Set (Fin J.n), min S.ncard Sᶜ.ncard ≤ A*(Lax920634.EdgeExpansion.edgeBoundary J.graph S).ncard) :
    write B c M.bits J.bits = (PortWiring.assemble P M enough size degrees expand).instanceOf.bits := by
  let W := PortWiring.assemble P M enough size degrees expand
  have fit (i : Fin M.n) : incidence M i + 2 ≤ P.count :=
    (Nat.add_le_add_right ((Finset.le_sup (Finset.mem_univ i) (f := incidence M)).trans (le_max_right _ _)) 2).trans enough
  have matrix (u v : Fin (M.n*J.n)) : cell B M.bits J.bits u v ↔ W.output.graph.Adj u v := by
    let x := (finProdFinEquiv (m := M.n) (n := J.n)).symm u
    let y := (finProdFinEquiv (m := M.n) (n := J.n)).symm v
    rw [cell,graphOrder_gadget]
    exact edge_spec B M bound P agree mono fit x.1 y.1 x.2 y.2
  rw [write,IncidenceTable.order_M,graphOrder_gadget]
  exact congrArg (fun bits => encodeNat (M.n*J.n) ++ bits ++ encodeNat (40002*(2+2*c)*M.n^2+1))
    (square_eq _ W.output.graph matrix)

private theorem make (B c A : ℕ) (M : Multigraph) (pos : 0<M.n) (bound : M.edgeCount ≤ (B : ℚ)*(M.n : ℚ)^2)
    (F : ℕ → Gadget) (spec : ∀ b, 0 < b →
      let J := F b
      J.n ≤ c*b ∧ J.graph.IsBipartite ∧
      (∀ v, (J.graph.neighborSet v).ncard = 2 ∨ (J.graph.neighborSet v).ncard = 3) ∧
      (∀ v ∈ ports J, (J.graph.neighborSet v ∩ ports J).ncard = 1) ∧
      2*(b+2) ≤ (ports J).ncard ∧
      ∀ U : Set (Fin J.n), min U.ncard Uᶜ.ncard ≤ A*(Lax920634.EdgeExpansion.edgeBoundary J.graph U).ncard) :
    ∃ W : Assembly M c A, write B c M.bits (F (request M)).bits = W.instanceOf.bits := by
  let J := F (request M)
  have req : 0 < request M := (pow_pos pos 2).trans_le (le_max_left _ _)
  obtain ⟨size,col,deg,pairs,large,exp⟩ := spec (request M) req
  have card := (ports J).ncard_le_card
  rw [Nat.card_fin] at card
  have positive : 0 < J.n := by change 2*(request M+2) ≤ (ports J).ncard at large; omega
  let color : J.graph.Coloring (Fin 2) := ⟨PortColor.color J.graph ⟨0,positive⟩,PortColor.proper J.graph _ col.some A exp⟩
  let P := ofColor J color pairs
  have agree : ColorsAgree P := canonical_colors J positive col.some A exp pairs
  have many : request M+2 ≤ P.count := by
    have n := P.number_ports
    change 2*(request M+2) ≤ (ports J).ncard at large
    omega
  exact ⟨PortWiring.assemble P M many size deg exp,write_spec B c A M bound J P agree (ofColor_mono _ _ _) many size deg exp⟩

/--
---
conclusion: Lax113256.CubicWiring.wire
---
Read the ordered multiplicity table and request enough port pairs. Compute the gadget
bipartition by expanding even layers, then number left ports in increasing order.
Row prefix sums identify each parallel-edge slot and its reverse. The adjacency matrix
and threshold are written by a finite-alphabet polynomial-time machine.
-/
theorem wire (c A : ℕ) (_hc : 0<c) (_hA : 0<A) (family : Family c A)
    (h : ℕ) (hh : 0<h) (M : Formula → Multigraph) (time : Polytime encodeFormula Multigraph.bits M)
    (bounded : Multigraph.BoundedEdges M) (size : ∀ F, h ≤ (M F).n) :
    ∃ W : (F : Formula) → Assembly (M F) c A, Polytime encodeFormula Instance.bits (fun F => (W F).instanceOf) := by
  obtain ⟨G,gadgetTime,spec⟩ := family
  obtain ⟨B,bound⟩ := bounded
  choose W emits using fun x => make B c A (M x) (hh.trans_le (size x)) (bound x) G spec
  obtain ⟨m,hm,reads⟩ := EncodedPrograms.extend time
  obtain ⟨g,hg,produces⟩ := EncodedPrograms.extend gadgetTime
  let z (x : Word) := g (List.replicate (IncidenceTable.needed B (m x)) true)
  have hz : z ∈ FP := mem_FP_comp ((IncidenceTable.needed_fp B).comp hm).mem_FP hg
  refine ⟨W,EncodedPrograms.realize _ _ _ _ (write_fp B c hm hz) ?_⟩
  intro x
  simp only [z,reads,IncidenceTable.needed_M B _ (bound x),produces]
  exact emits x

end
end Lax113256Proofs.WiringWriter
