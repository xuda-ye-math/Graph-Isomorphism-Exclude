module

public import GIReduce.Vector.Affine.Principal.SlotCost
public import GIReduce.Vector.Affine.Principal.Abelian

@[expose] public section

/-!
# One step in the sequence of normal centralizers

Each layer pays for its permutation domain and its index contribution.
When letters are retained, the latter charges only the outer signs and
the permutations of the simple factors.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

def unitWidth (d a m : ℕ) := abelianCap m + Job.Seed.cap d a + d + 1

def smallLetters (R : ℕ) := 5 * (R.sqrt + 1)

def unitBase (d a R m : ℕ) :=
  abelianCap m + 2 * Job.Seed.cap d a + (smallLetters R).factorial + 2

def unitFee (d a R m : ℕ) := unitBase d a R m * (m^2 + 1)

theorem unretained {R n : ℕ} (h : ¬ R ≤ (n / 5)^2) : n ≤ smallLetters R := by
  rw [sq] at h
  have := Nat.le_sqrt.mpr (le_of_not_ge h)
  unfold smallLetters
  omega

structure Advance (N : Frame.{0,0} p P d) (K : N.NormalNode) (a R : ℕ) where
  layer : N.NormalNode
  below : layer.group ≤ K.group
  center : N.action.layerCenter layer.group = N.action.intertwiners ⊤
  quotient : N.LayerMap layer.group
  packet : N.Packet K
  inside : packet.chosen.group ≤ layer.group
  hidden : quotient.map.ker ≤ packet.data.invisible
  listed : ℕ
  limit : listed ≤ Tables.Fixed.Recognition.listingBound d (Fintype.card P)
  slots : ℕ
  kept : ℕ
  positive : 0 < slots
  charge : 2 ^ slots ≤ N.action.slotDegree layer.group
  retain : R ^ kept ≤ N.action.slotDegree layer.group ^ 4
  width : quotient.size ≤ slots * unitWidth d a N.dimension
  letters : packet.data.letters.count ≤ kept * d
  index : quotient.map.ker.index ≤
    unitFee d a R N.dimension ^ slots * Nat.card packet.data.letters.Product

namespace Advance

variable {K : N.NormalNode} {a R : ℕ} (A : N.Advance K a R)
    [DecidableEq P]

abbrev next := A.quotient.next K

variable (he : IsField (N.action.intertwiners ⊤))
    (hs : N.action.Simple)

theorem smaller : A.next.group ≤ K.group := inf_le_left

theorem silent : A.next.group ≤ A.packet.data.invisible := inf_le_right.trans A.hidden

theorem centralized : A.packet.chosen.group ≤ (N.action.layerAction A.next.group).ker :=
  fun g hg => (N.action.layerAction_ker _ _).mpr fun k hk =>
    (A.quotient.centralizes K k hk g (A.inside hg)).symm

variable [Nontrivial N.V]

include he hs in
theorem drop : N.action.slotDegree A.layer.group * N.action.slotDegree A.next.group ≤
    N.action.slotDegree K.group := by
  have := N.action.normal_semisimple he hs A.layer.group
  have := N.action.layer_simple he A.layer.group A.center
  exact N.action.degree_drop he A.below A.smaller A.center (fun g hg k hk =>
    (A.quotient.centralizes K k hk g hg).symm)

include he hs in
theorem strict : N.action.slotDegree A.next.group < N.action.slotDegree K.group := by
  have h := A.charge
  have h₂ := Nat.lt_two_pow_self (n := A.slots)
  have hp := A.positive
  have h' := Nat.mul_lt_mul_of_pos_right (show 1 < N.action.slotDegree A.layer.group by omega)
    (N.action.slotDegree_pos he A.next.group)
  rw [one_mul] at h'
  exact h'.trans_le (A.drop he hs)

end Advance
end GI.Vector.Affine.Frame
