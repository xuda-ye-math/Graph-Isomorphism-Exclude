module

public import GIReduce.LogSquared.Coordinates.LightChild

@[expose] public section

/-!
# The actual cover, kernel and lifted domain at the light cutoff
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

open GI.Position.Batches.Mixed

theorem LinearLayout.shrink {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u r p : ℕ}
    (h : LinearLayout A w u r p) (hc : 3 ≤ Nat.clog 2 (u+2))
    (hl : ∀ i, w i < Nat.clog 2 (u+2)) : LinearLayout A w u (Nat.clog 2 (u+2)) p :=
  ⟨h.slots,h.lower,hc,le_rfl,h.charts,fun _ => (hl _).le,h.letters⟩

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

variable (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)

variable [Fintype (Whole C c main O)] (s : List R.group) (hs : listGroup s = R.limit c main O)

variable (D : R.atlas c main O s hs)


set_option exponentiation.threshold 1024 in
theorem light_domain (m : ℕ) :
    Cutoff.slots m * 2^(Cutoff.threshold m ^ 2) ≤ (m+2)^770 := by
  have ht := Cutoff.threshold_square m
  have hs := Cutoff.slots_upper m
  have h : 2 ^ Nat.clog 2 (m+2) ≤ (m+2)^2 :=
    (GI.Binary.pow_clog_le (by omega)).trans (by nlinarith)
  refine (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le).trans ?_
  rw [← pow_add]
  refine (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Cutoff.slots m + Cutoff.threshold m ^ 2 ≤ Nat.clog 2 (m+2)*385 by omega)).trans ?_
  rw [pow_mul]
  exact (Nat.pow_le_pow_left h 385).trans_eq (pow_mul _ 2 385).symm

variable (hl : ∀ i, R.costs c main O s hs i < Cutoff.threshold N.action.weight)
include hl

theorem narrow :
    LinearLayout (R.tableAt c main O s hs) (R.costs c main O s hs)
      (Cutoff.slots N.action.weight) (Cutoff.threshold N.action.weight) p :=
  (R.linear c main O (R.scanBlocks c main O s hs)).shrink (Cutoff.threshold_lower _) hl

theorem narrow_size :
    let z := (N.action.weight + 2)^770
    Nat.card D.lifted.Point ≤ z ∧
    (R.above c main O s hs D).length ≤ s.length + z ∧
    (R.pairing c main O s hs D).kernel.length ≤ s.length +
      (z + Fintype.card P) * (Fintype.card P + z) := by
  have h := R.narrow c main O s hs hl
  have hx := light_domain N.action.weight
  refine ⟨(D.domain h).trans hx,?_,?_⟩
  · apply (D.raised_length h _).trans
    rw [R.joint_size]
    exact Nat.add_le_add_left hx _
  have he : (R.inside c main O s hs).length = s.length := by
    rw [inside,GI.FiniteAlgebra.Transport.asMembers,List.length_map,List.length_attach]
  apply (D.paired_size (R.originalPerm c main O) (R.original_faithful c main O)
    (R.φ c main O s hs) (R.inside c main O s hs) h).trans
  exact Nat.add_le_add he.le (Nat.mul_le_mul (Nat.add_le_add_right hx _)
    (Nat.add_le_add_left hx _))

end Row
end Native
end
end GI.LogSquared.Coordinates

