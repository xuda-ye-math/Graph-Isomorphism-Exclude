module

public import GITheory.Vector.Source.Permutation.Minimum
public import GITheory.Group.Height.Extension

@[expose] public section

/-!
# The multiset of minimum indices of nonabelian composition factors

Every nonabelian quotient contributes one entry, including repeated
isomorphism types. The composition-factor tally gives independence
from the chain and additivity in exact sequences.
-/

noncomputable section

namespace GI

universe u

open scoped Classical in
def CompositionChain.minIndices : {G : Type u} → [Group G] → CompositionChain G → Multiset ℕ
  | _, _, @trivial _ _ _ => 0
  | G, _, @step _ _ N _ _ rest =>
    if IsMulCommutative (G ⧸ N) then rest.minIndices
    else rest.minIndices + {Simple.minIndex (G ⧸ N)}

namespace Vector.Source.Permutation

open GI.Simple

open scoped Classical in
def indexWeight : Height.Weight.{u} (Multiset ℕ) where
  get T := if IsMulCommutative T then 0 else {minIndex T}
  congr := by
    intro G H _ _ e
    have he : IsMulCommutative G ↔ IsMulCommutative H :=
      e.isMulCommutative
    simp only [he,minIndex_congr e]

def indices (G : Type u) [Group G] [Finite G] : Multiset ℕ := indexWeight.total G

namespace indices

variable {G H T : Type u} [Group G] [Group H] [Group T] [Finite G] [Finite H] [Finite T]

theorem congr (e : G ≃* H) : indices G = indices H := indexWeight.total_congr e

theorem trivial (G : Type u) [Group G] [Finite G] [Subsingleton G] :
    indices G = 0 := indexWeight.total_zero G

theorem simple [IsSimpleGroup T] (h : ¬ IsMulCommutative T) :
    indices T = {minIndex T} := by
  rw [indices,indexWeight.total_simple]
  simp [indexWeight,h]

theorem abelian_simple [IsSimpleGroup T] (h : IsMulCommutative T) :
    indices T = 0 := by
  rw [indices,indexWeight.total_simple]
  simp [indexWeight,h]

theorem surjection (p : G →* H) (hp : Function.Surjective p) :
    indices G = indices p.ker + indices H := indexWeight.surjection p hp

theorem kernel (p : G →* H) : indices G = indices p.ker + indices p.range :=
  indexWeight.kernel p

theorem quotient (N : Subgroup G) [N.Normal] :
    indices G = indices N + indices (G ⧸ N) := indexWeight.quotient N

theorem prod : indices (G × H) = indices G + indices H := indexWeight.prod

theorem power (T I : Type u) [Group T] [Finite T] [Finite I] :
    indices (I → T) = Nat.card I • indices T := by
  let P (J : Type u) : Prop := ∀ [Finite J], indices (J → T) = Nat.card J • indices T
  suffices P I from this
  apply Finite.induction_empty_option
  · intro J K e hj _
    have : Finite J := Finite.of_equiv K e.symm
    rw [← congr (MulEquiv.arrowCongr e (MulEquiv.refl T)),← Nat.card_congr e]
    exact hj
  · intro _
    rw [trivial]
    simp
  intro J _ ih _
  let e : (Option J → T) ≃* T × (J → T) :=
    { (Equiv.piOptionEquivProd (β := fun _ : Option J => T)) with map_mul' := fun _ _ => rfl }
  have he : Nat.card (Option J) = Nat.card J + 1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_option,Nat.card_eq_fintype_card]
  rw [congr e,prod,he,ih,add_smul,one_smul,add_comm]

theorem chain (d : CompositionChain G) : d.minIndices = indices G := by
  revert ‹Finite G›
  induction d with
  | trivial G => intro _; exact (trivial G).symm
  | step N d ih =>
    intro _
    rw [CompositionChain.minIndices,quotient N,ih]
    split
    next h => rw [abelian_simple h,add_zero]
    next h => rw [simple h]

theorem solvable (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] : indices G = 0 := by
  obtain ⟨d⟩ := CompositionChain.exists_for G
  revert ‹Finite G› ‹Group.IsSolvable G›
  induction d with
  | trivial G => intro _ _; exact trivial G
  | @step G _ N _ _ d ih =>
    intro _ _
    have h : IsMulCommutative (G ⧸ N) := by
      by_contra h
      have := Simple.perfect_of_nonabelian h
      exact Group.IsPerfect.not_isSolvable (G ⧸ N) inferInstance
    rw [quotient N,abelian_simple h,add_zero]
    exact ih

theorem through_solvable (p : G →* H) [Group.IsSolvable p.ker] :
    indices G = indices p.range := by
  rw [kernel p,solvable p.ker,zero_add]

end indices
end Vector.Source.Permutation
end GI
