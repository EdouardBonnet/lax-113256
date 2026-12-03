import Lax113256Proofs.PortIndex
import Lax113256Proofs.RouteTest
import Lax113256Proofs.PortWiring

namespace Lax113256Proofs.WiredAdjacency

open Lax113256.PortExpanders Lax113256.Hierarchies Lax113256.CubicWiring
open Lax113256Proofs.PortIndex Lax113256Proofs.PortPairs Lax113256Proofs.IncidenceSlots Lax113256Proofs.RouteTest
open Lax113256Proofs.CapacityEncoding Lax113256Proofs.WiringMatrix Lax113256Proofs.ThresholdArithmetic
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
noncomputable section
open scoped Classical

def forward (B : ℕ) (m z : Word) (i a j b : ℕ) :=
  isLeft z a ∧ isPort z b ∧ ∃ d < graphOrder z, isLeft z d ∧ adj z d b ∧
    sends B m (before z (graphOrder z)) i (before z a) j (before z d)

theorem forward_fp (B : ℕ) {m z : Word → Word} {i a j b : Word → ℕ}
    (hm : m ∈ FP) (hz : z ∈ FP) (hi : UnaryFn i) (ha : UnaryFn a) (hj : UnaryFn j) (hb : UnaryFn b) :
    FPPred fun t => forward B (m t) (z t) (i t) (a t) (j t) (b t) := by
  apply (left_fp hz ha).and
  apply (port_fp hz hb).and
  apply any_fp (graphOrder_fp.comp hz)
  have z' := mem_FP_comp pairFst_mem_FP hz
  apply (left_fp z' UnaryFn.index).and
  apply (adj_fp z' UnaryFn.index hb.lift).and
  exact sends_fp B (mem_FP_comp pairFst_mem_FP hm) (before_fp hz (graphOrder_fp.comp hz)).lift
    hi.lift (before_fp hz ha).lift hj.lift (before_fp z' UnaryFn.index)

def edge (B : ℕ) (m z : Word) (i a j b : ℕ) := (i=j ∧ adj z a b) ∨ forward B m z i a j b ∨ forward B m z j b i a

theorem edge_fp (B : ℕ) {m z : Word → Word} {i a j b : Word → ℕ}
    (hm : m ∈ FP) (hz : z ∈ FP) (hi : UnaryFn i) (ha : UnaryFn a) (hj : UnaryFn j) (hb : UnaryFn b) :
    FPPred fun t => edge B (m t) (z t) (i t) (a t) (j t) (b t) :=
  ((FPPred.eq hi hj).and (adj_fp hz ha hb)).or ((forward_fp B hm hz hi ha hj hb).or (forward_fp B hm hz hj hb hi ha))

variable (B : ℕ) (M : Multigraph) (bound : M.edgeCount ≤ (B : ℚ)*(M.n : ℚ)^2)
variable {J : Gadget} (P : Pairs J) (hc : ColorsAgree P) (mono : StrictMono P.L) (two : ∀ i, incidence M i + 2 ≤ P.count)

include bound hc mono in
private theorem forward_slots (i j : Fin M.n) (a b : Fin J.n) :
    forward B M.bits J.bits i a j b ↔ ∃ (r s : Fin P.count), P.L r=a ∧ P.R s=b ∧ routing M P.count two (i,r)=(j,s) := by
  rw [forward,graphOrder_gadget,left_spec P hc,PortIndex.count P hc]
  constructor
  · rintro ⟨⟨r,rfl⟩,hb,d,hd,left,db,test⟩
    let v : Fin J.n := ⟨d,hd⟩
    obtain ⟨s,eq⟩ := (left_spec P hc v).mp left
    have right := (at_right P s b).mp ⟨hb,eq ▸ (adj_gadget J v b).mp db⟩
    have hval : d=(P.L s).val := (congrArg Fin.val eq).symm
    rw [hval,rank P hc mono,rank P hc mono] at test
    exact ⟨r,s,rfl,right.symm,(RouteTest.spec B M bound _ two i j _ _).mp test⟩
  · rintro ⟨r,s,rfl,rfl,route⟩
    have right := (at_right P s (P.R s)).mpr rfl
    refine ⟨⟨r,rfl⟩,right.1,(P.L s).val,(P.L s).isLt,(left_spec P hc _).mpr ⟨s,rfl⟩,(adj_gadget J _ _).mpr right.2,?_⟩
    rw [rank P hc mono,rank P hc mono]
    exact (RouteTest.spec B M bound _ two i j r s).mpr route

include bound hc mono in
private theorem forward_pair (i j : Fin M.n) (a b : Fin J.n) :
    forward B M.bits J.bits i a j b ↔ ∃ s, (i,a)=PortWiring.L P s ∧ (j,b)=PortWiring.R P (routing M P.count two s) := by
  rw [forward_slots B M bound P hc mono two]
  constructor
  · rintro ⟨r,s,rfl,rfl,h⟩
    exact ⟨(i,r),rfl,by rw [h]; rfl⟩
  · rintro ⟨⟨k,r⟩,ha,hb⟩
    obtain rfl : i=k := congrArg Prod.fst ha
    exact ⟨r,(routing M P.count two (i,r)).2,(congrArg Prod.snd ha).symm,(congrArg Prod.snd hb).symm,Prod.ext (congrArg Prod.fst hb).symm rfl⟩

include bound hc mono in
theorem edge_spec (i j : Fin M.n) (a b : Fin J.n) :
    edge B M.bits J.bits i a j b ↔ (PortWiring.graph P (routing M P.count two)).Adj (i,a) (j,b) := by
  rw [edge,Fin.val_inj,adj_gadget,forward_pair B M bound P hc mono two,forward_pair B M bound P hc mono two]
  rfl

end
end Lax113256Proofs.WiredAdjacency
