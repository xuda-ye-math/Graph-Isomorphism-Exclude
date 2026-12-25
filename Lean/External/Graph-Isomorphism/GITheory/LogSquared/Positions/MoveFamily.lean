module

public import GITheory.LogSquared.Positions.MoveRealize

@[expose] public section

/-!
# Block data on individual simple groups and their joint product
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement

/-- A transitive permutation group on the blocks suffices. -/
structure Family (T : Type) [Group T] (b c : ℕ) where
  count : ℕ
  positive : 0 < count
  D : Type
  S : Type
  groupD : Group D
  groupS : Group S
  perfectD : Group.IsPerfect D
  perfectS : Group.IsPerfect S
  simpleS : IsSimpleGroup S
  finiteS : Finite S
  blocks : Blocks T (fun _ : Fin count => D) (fun _ => S)
  transitive : ∀ i k, ∃ (q : T) (σ : Equiv.Perm (Fin count)), σ i = k ∧ blocks.Rotates q σ
  short : Blocks.Short (⊤ : Subgroup D) b
  price : Nat.clog 2 (Nat.card T) ≤ c * count^2 * Nat.clog 2 (Simple.minIndex S)

attribute [instance] Family.groupD Family.groupS Family.perfectD Family.perfectS
  Family.simpleS Family.finiteS

end Movement

namespace Movement
namespace Family
variable {J : Type} {T : J → Type} [∀ j, Group (T j)] {b c : ℕ}
    (A : ∀ j, Family (T j) b c)

abbrev Indices := Σ j, Fin (A j).count

def first : J ↪ Indices A :=
  ⟨fun j => ⟨j,0,(A j).positive⟩,fun _ _ he => congrArg Sigma.fst he⟩

abbrev Source (i : Indices A) := (A i.1).D
abbrev SimpleAt (i : Indices A) := (A i.1).S

variable [DecidableEq J]

def place (i : Indices A) : Source A i →* ∀ j, T j :=
  (MonoidHom.mulSingle T i.1).comp ((A i.1).blocks.put i.2)

theorem place_inj (i : Indices A) : Injective (place A i) := by
  intro x y he
  have h := congrFun he i.1
  simp only [place,MonoidHom.comp_apply,MonoidHom.mulSingle_apply,Pi.mulSingle_eq_same] at h
  exact (A i.1).blocks.faithful _ h

theorem disjoint : Pairwise fun i k => ∀ x y, Commute (place A i x) (place A k y) := by
  rintro ⟨j,i⟩ ⟨l,k⟩ h x y
  by_cases e : j = l
  · subst l
    have hi : i ≠ k := fun he => h (by rw [he])
    exact ((A j).blocks.commute hi x y).map (MonoidHom.mulSingle T j)
  exact Pi.mulSingle_commute e _ _

def combined : Blocks (∀ j, T j) (Source A) (SimpleAt A) where
  put := place A
  faithful := place_inj A
  commute := disjoint A
  read i := (A i.1).blocks.read i.2
  onto i := (A i.1).blocks.onto i.2
  central i := (A i.1).blocks.central i.2

end Family
end Movement

end GI.LogSquared.Positions
end

