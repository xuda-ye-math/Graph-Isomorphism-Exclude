module

public import GITheory.Position.Wreath
public import GIReduce.Algebra.Finite.ProjectiveRows

@[expose] public section

/-!
# From small perfect corrections to a source stabilizer

The cyclic-space condition is independent of the scalar normalization.
The proof handles a zero vector as well. A perfect subgroup of empty
support is trivial when the position map is faithful.
-/

namespace GI.Position.Batches

open GI.FiniteAlgebra Module MulOpposite WreathAction

universe v

variable {S H F V A : Type*} [Group S] [Group H] [Field F] [AddCommGroup V] [Module F V]
  [Ring A] [Algebra F A] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]
  {G X : Type v} [Group G] [Fintype X] (f : S →* Wreath G X)
  (ρ : ProjectiveRight F H V) (p : S →* H)

def mixedSet (A : Type*) [Ring A] [Module Aᵐᵒᵖ V] (x y : V) : Set H :=
  {g | ∃ u : Aˣ, op u.val • ρ.act g x = y}

variable {m : ℕ} (a : Basis (Fin m) F A)
  (hc : ∀ g x (r : A), ρ.act g (op r • x) = op r • ρ.act g x)

include hc in
theorem mixedSet_eq (x y : V) :
    mixedSet ρ A x y = {g | ρ.subspaces.act (rowSpan F (cyclicRows a x)) g =
      rowSpan F (cyclicRows a y)} := by
  ext g
  simp only [mixedSet, Set.mem_ofPred_eq, ρ.cyclic_map a hc, cyclicRows_iff]

theorem empty_support (hf : Function.Injective f) (L : Subgroup S)
    (hl : (slots f).support L = ∅) : L = ⊥ := by
  apply bot_unique
  intro g hg
  have H (i : X) : (f g).outer i = i ∧ (f g).base i = 1 := by
    by_contra hn
    have hi := (support_iff f).mpr ⟨g,hg,not_and_or.mp hn⟩
    simp [hl] at hi
  refine Subgroup.mem_bot.mpr (hf ?_)
  rw [map_one]
  exact Wreath.ext (funext fun i => (H i).2) (Equiv.Perm.ext fun i => (H i).1)

def SmallFix (A : Type*) [Ring A] [Module Aᵐᵒᵖ V] (t : ℕ) (x : V) : Prop :=
  ∀ L : Subgroup S, Group.IsPerfect L → (slots f).support L ≠ ∅ →
    ((slots f).support L).card ≤ t → ∀ g ∈ L, p g ∈ mixedSet ρ A x x

include hc in
theorem kernel_fixes (hf : Function.Injective f) {t : ℕ} {x : V}
    (h : SmallFix f ρ p A t x) :
    (slots f).kernel t ≤ (ρ.subspaces.comap p).stabilizer (rowSpan F (cyclicRows a x)) := by
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨L,hp,hl,hg⟩
  by_cases he : (slots f).support L = ∅
  · rw [empty_support f hf L he, Subgroup.mem_bot] at hg
    exact hg.symm ▸ Subgroup.one_mem _
  · have hm := h L hp he hl g hg
    rw [mixedSet_eq ρ a hc] at hm
    exact hm

end GI.Position.Batches
