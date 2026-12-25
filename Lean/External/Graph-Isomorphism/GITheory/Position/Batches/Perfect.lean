module

public import GITheory.Position.Batches.Scheme

@[expose] public section

/-!
# Recovering the source correction on a perfect subgroup

The group acting inside the batch may be only a homomorphic image of
the perfect subgroup in the relaxed answer. Compare its two entries in
each common cell, apply algebraic separation to the perfect image in
the batch stabilizer, then lift inverse restrictions to ambient units.
-/

namespace GI.Position.Batches.Context.Corrections

open Module WreathAction

universe u v

variable {F V C P : Type*} {H : Type u} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {M Y : Subgroup H} {U W : Submodule F V}
  {G X : Type v} [Group G] [Fintype X] [DecidableEq X]
  (E : D.Corrections M U) (w : M →* Wreath G X)

theorem correct_perfect_for [Finite M] [Finite F] [FiniteDimensional F U] [FiniteDimensional F C]
    [Group P] [Group.IsPerfect P] (p : P →* M) (s : Scheme)
    (base : s = .full → DoubleTest.{u,v})
    (hw : Function.Injective w) {I : Finset X} {t : ℕ} (hI : I.Nonempty) (ht : I.card ≤ t)
    (hs : ∀ g i, i ∉ I → (w (p g)).outer i = i ∧ (w (p g)).base i = 1)
    {x : U} (hu : U = D.orbitSpan Y x.val) (hc : D.Commutes Y M) {y : V} {z : H}
    (h₀ : D.entry (E.extraFor w t s) x W y z)
    (he : ∀ g, D.entry (E.extraFor w t s) x W y ((p g).val * z)) :
    ∀ g, ∃ c : Cˣ, D.move (p g).val c x.val = x.val := by
  have h (g : P) := D.same_cell (he g) h₀ (p g).property hu hc
    (E.central_for w s hI ht hc) (E.induced_for w t s) E
  let q := (M.subtype.comp p).codRestrict (D.batchGroup M U) (fun g => (h g).choose)
  have hp : Group.IsPerfect q.range := perfect_image q.rangeRestrict q.rangeRestrict_surjective
  have hq : (slots (D.batchMap U w)).support q.range ⊆ I := by
    intro i hi
    obtain ⟨_,⟨g,rfl⟩,hg⟩ := (support_iff _).mp hi
    by_contra hn
    obtain ⟨ho,hb⟩ := hs g i hn
    exact hg.elim (fun he => he ho) (fun he => he hb)
  have hm : ∀ k ∈ q.range, (E.lift k).val ∈ E.extraFor w t s := by
    rintro _ ⟨g,rfl⟩
    exact (h g).choose_spec
  intro g
  exact D.corrects (E.carries (q g)) x
    (E.separates_for w s base hw hI ht q.range hq hm (q g) ⟨g,rfl⟩)

theorem correct_perfect [Finite M] [Finite F] [FiniteDimensional F U] [FiniteDimensional F C]
    [Group P] [Group.IsPerfect P] (p : P →* M) (base : DoubleTest.{u,v})
    (hw : Function.Injective w) {I : Finset X} {t : ℕ} (hI : I.Nonempty) (ht : I.card ≤ t)
    (hs : ∀ g i, i ∉ I → (w (p g)).outer i = i ∧ (w (p g)).base i = 1)
    {x : U} (hu : U = D.orbitSpan Y x.val) (hc : D.Commutes Y M) {y : V} {z : H}
    (h₀ : D.entry (E.extra w t) x W y z)
    (he : ∀ g, D.entry (E.extra w t) x W y ((p g).val * z)) :
    ∀ g, ∃ c : Cˣ, D.move (p g).val c x.val = x.val :=
  E.correct_perfect_for w p .full (fun _ => base) hw hI ht hs hu hc h₀ he

end GI.Position.Batches.Context.Corrections
