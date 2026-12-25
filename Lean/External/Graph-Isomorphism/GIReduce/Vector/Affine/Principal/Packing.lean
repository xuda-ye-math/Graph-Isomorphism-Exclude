module

public import GIReduce.Vector.Affine.Principal.LargeLayer

@[expose] public section

/-!
# Combining the permutation quotients

The full permutation image and the alternating subproduct have different
uses. The former has a short domain while the latter has a small index.
We keep both maps and both estimates through each centralizer step.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

open Equiv Subgroup

def direct {G : Type} [Group G] {r s : ℕ} (f : G →* Perm (Fin r)) (g : G →* Perm (Fin s)) :
    G →* Perm (Fin (r+s)) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp ((Perm.sumCongrHom _ _).comp (f.prod g))

theorem direct_ker {G : Type} [Group G] {r s : ℕ}
    (f : G →* Perm (Fin r)) (g : G →* Perm (Fin s)) :
    (direct f g).ker = f.ker ⊓ g.ker := by
  unfold direct
  erw [MonoidHom.ker_comp_of_injective _ _ finSumFinEquiv.permCongrHom.injective,
    MonoidHom.ker_comp_of_injective _ _ Perm.sumCongrHom_injective]
  ext x
  exact Prod.ext_iff

theorem card_step {G : Type} [Group G] [Finite G] (K H : Subgroup G) :
    Nat.card K ≤ H.index * Nat.card (K ⊓ H : Subgroup G) := by
  apply le_of_mul_le_mul_left _ (show 0 < K.index from Nat.card_pos (α := G ⧸ K))
  rw [index_mul_card,← mul_assoc]
  exact (K ⊓ H).index_mul_card.symm.le.trans
    (Nat.mul_le_mul_right _ Subgroup.index_inf_le)

structure Packing (N : Frame.{0,0} p P d) (K : N.NormalNode) (a R : ℕ) where
  size : ℕ
  map : N.G →* Perm (Fin size)
  kernel : K.group ⊓ map.ker ≤ N.Scalars
  packet : N.Packet K
  slots : ℕ
  kept : ℕ
  charge : 2 ^ slots ≤ N.action.slotDegree K.group
  retain : R ^ kept ≤ N.action.slotDegree K.group ^ 4
  width : size ≤ slots * unitWidth d a N.dimension
  letters : packet.data.letters.count ≤ kept * d
  index : Nat.card K.group ≤ unitFee d a R N.dimension ^ slots * Nat.card packet.chosen.group

namespace Packing

variable {K : N.NormalNode} {a R : ℕ} [Nontrivial N.V]
    (he : IsField (N.action.intertwiners ⊤))

def finish (h : K.group ≤ N.Scalars) : N.Packing K a R where
  size := 0
  map := 1
  kernel := inf_le_left.trans h
  packet := Packet.finish K h
  slots := 0
  kept := 0
  charge := by rw [pow_zero]; exact N.action.slotDegree_pos he _
  retain := by rw [pow_zero]; exact Nat.pow_pos (N.action.slotDegree_pos he _)
  width := Nat.zero_le _
  letters := Nat.zero_le _
  index := by rw [pow_zero,one_mul]; exact le_rfl

variable [DecidableEq P] (hs : N.action.Simple) (A : N.Advance K a R)
    (B : N.Packing A.next a R)

omit [Nontrivial N.V] in
theorem joined :
    Nat.card K.group ≤ unitFee d a R N.dimension ^ (A.slots+B.slots) *
      Nat.card (A.packet.chosen.group ⊔ B.packet.chosen.group : Subgroup N.G) := by
  have h := A.packet.data.join_card A.packet.onto (B.packet.below.trans A.silent)
  refine (card_step _ A.quotient.map.ker).trans
    ((Nat.mul_le_mul A.index B.index).trans ?_)
  rw [pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul_left _ h

def prepend : N.Packing K a R where
  size := A.quotient.size + B.size
  map := direct A.quotient.map B.map
  kernel := by
    rw [direct_ker,← inf_assoc]
    exact B.kernel
  packet := A.packet.append B.packet A.smaller A.centralized A.silent
  slots := A.slots + B.slots
  kept := A.kept + B.kept
  charge := by
    rw [pow_add]
    exact (Nat.mul_le_mul A.charge B.charge).trans (A.drop he hs)
  retain := by
    rw [pow_add]
    refine (Nat.mul_le_mul A.retain B.retain).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (A.drop he hs) _
  width := by rw [add_mul]; exact Nat.add_le_add A.width B.width
  letters := by rw [add_mul]; exact Nat.add_le_add A.letters B.letters
  index := joined A B

end Packing
end GI.Vector.Affine.Frame
