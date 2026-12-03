import Lax920634.GraphEncoding
import Lax113256Proofs.BitBlocks
import Lax920634.PolynomialConstruction
import Lax323828Proofs.PCPFoundation.Classes.PCP.Internal.UnaryList
import Lax323828Proofs.RegisteredBridge.GraphAlgorithm
import Lax323828Proofs.RegisteredBridge.MultitapeTransducer

namespace Lax113256Proofs.PortTable

open Lax641446.GapReduction
open Lax113256Proofs.BitBlocks Lax113256Proofs.ThresholdArithmetic
open Lax920634.GraphEncoding Lax920634.ZigZagConstruction
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity Lax323828Proofs.RegisteredBridge

attribute [local irreducible] Lax920634.SeedSearch.seedDegree Lax920634.SeedSearch.poweringExponent
attribute [local irreducible] Lax920634.ZigZagConstruction.degree Lax920634.ZigZagConstruction.order selectedLevel

noncomputable section
open scoped Classical
private def words (k : ℕ) := (records k).map fun p => (List.replicate p.1 true,List.replicate p.2 true)

private theorem table_encoding (k : ℕ) : encoding k = DataEncode.bitstringEncode (words k) := by
  have b (v : Bool) : encodeBit v = DataEncode.bitstringEncode v := by
    cases v <;> simp [encodeBit,DataEncode.bitstringEncode_def,DataEncode.encode,Data.toBits_l]
  have w (v : List Bool) : encodeWord v = DataEncode.bitstringEncode v := by
    rw [DataEncode.bitstringEncode_list,encodeWord,show encodeBit = DataEncode.bitstringEncode from funext b,List.flatMap_def]
  have record_code (p : ℕ × ℕ) : encodeRecord p = DataEncode.bitstringEncode (List.replicate p.1 true,List.replicate p.2 true) := by
    unfold encodeRecord
    rw [w,w]
    simp only [DataEncode.bitstringEncode_def,DataEncode_pair,Data.toBits_l,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
  unfold encoding
  rw [DataEncode.bitstringEncode_list,show encodeRecord = _ from funext record_code]
  simp [words,List.flatMap_def,List.map_map,Function.comp_def]

private def table (z : Word) := construct (true :: true :: z)

private theorem table_fp : table ∈ FP := by
  obtain ⟨M⟩ := Lax920634.PolynomialConstruction.polynomial_time
  have run : construct ∈ FP := encoded_mem_FP (enc := id) (f := construct) M
  exact mem_FP_comp (g := construct) (mem_FP_comp (Cobham.cons_mem_FP true) (Cobham.cons_mem_FP true)) run

def count (z : Word) := (posCount (table z)).length
theorem count_fp : UnaryFn count := UnaryFn.length (posCount_mem_FP table_fp)
private theorem level (z : Word) : table z = encoding (selectedLevel (z.length+2)) := rfl
theorem count_eq (z : Word) : count z = order (selectedLevel (z.length+2)) := by
  simp only [count,level,table_encoding,posCount_eq,List.length_replicate,words,List.length_map,records,List.length_range]

def destination (z : Word) (x : ℕ) := (tableSnd (table z) x).length +
    Lax920634.ZigZagConstruction.degree*(tableFst (table z) x).length

theorem destination_fp {z : Word → Word} {x : Word → ℕ} (hz : z ∈ FP) (hx : UnaryFn x) :
    UnaryFn (fun t => destination (z t) (x t)) := by
  have ht : (fun t => table (z t)) ∈ FP := mem_FP_comp (f := z) (g := table) hz table_fp
  have l := UnaryFn.length (tableFst_mem_FP hx.mem_FP ht)
  have r := UnaryFn.length (tableSnd_mem_FP hx.mem_FP ht)
  simpa only [destination,List.length_replicate] using r.add ((UnaryFn.const _).mul l)

theorem destination_eq (z : Word) (x : Fin (order (selectedLevel (z.length+2)))) :
    destination z x = matchingNeighbor (selectedLevel (z.length+2)) x := by
  let k := selectedLevel (z.length+2)
  have hx : x.val < (words k).length := by simpa [k,words,records] using x.isLt
  let r := rotation k (x.val / Lax920634.ZigZagConstruction.degree,x.val % Lax920634.ZigZagConstruction.degree)
  have e : (words k)[x.val]'hx = (List.replicate r.1 true,List.replicate r.2 true) := by simp [words,records,r]
  have ht : table z = DataEncode.bitstringEncode (words k) := (level z).trans (table_encoding k)
  have fst := tableFst_eq (w := r.1) (c := r.2) hx e
  have snd := tableSnd_eq (w := r.1) (c := r.2) hx e
  rw [destination,ht,fst,snd,List.length_replicate,List.length_replicate]
  rfl

end
end Lax113256Proofs.PortTable
