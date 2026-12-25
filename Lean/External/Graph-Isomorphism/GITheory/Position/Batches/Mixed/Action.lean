module

public import GITheory.Position.Batches.Mixed.Factors
public import GITheory.Position.Batches.Mixed.Projection
public import GITheory.Position.Batches.Mixed.Carry
public import GITheory.Position.Batches.Mixed.Scalar
public import GITheory.Position.Batches.Family

@[expose] public section

/-!
# Disjoint-lift commutation for the mixed product

Only disjoint local elements require a commutation hypothesis. A local
element fixes every full letter factor, so perfection of that whole
factor suffices even when its batch part is small. On the retained
complement each letter factor is either trivial or itself perfect.
-/

namespace GI.Position.Batches.Mixed.Layout

open GI.FiniteAlgebra WreathAction

universe v

variable {G X : Type v} {ι F V C : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] [Field F] [AddCommGroup V] [Module F V] [Ring C] [Algebra F C]
  [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (A : Layout G X ι) (D : Context F A.ambient V C) (B : Finset X)

def LocalCommutes : Prop :=
  ∀ I J : Finset X, Disjoint I J →
    ∀ g ∈ A.batch I, A.LocalOnly g → ∀ v ∈ A.batch J, A.LocalOnly v →
      ∀ x, D.action.act g (D.action.act v x) = D.action.act v (D.action.act g x)

theorem kept_disjoint : Disjoint B (A.kept B) :=
  Finset.disjoint_left.mpr fun x hx hy => ((A.mem_kept B x).mp hy).1 hx

theorem kept_letter (i : ι) (hi : A.letter i) :
    A.kept B ∩ A.fiber i = ∅ ∨ 5 ≤ (A.kept B ∩ A.fiber i).card := by
  by_cases hs : 5 ≤ (A.fiber i \ B).card
  · have he : A.kept B ∩ A.fiber i = A.fiber i \ B := by
      ext x
      rw [Finset.mem_inter,mem_kept,Finset.mem_sdiff]
      constructor
      · exact fun ⟨h,h'⟩ => ⟨h',h.1⟩
      · rintro ⟨hx,hb⟩
        exact ⟨⟨hb,fun _ => by rw [(A.mem_fiber _ _).mp hx]; exact hs⟩,hx⟩
    exact Or.inr (he.symm ▸ hs)
  · left
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hk,hf⟩ := Finset.mem_inter.mp hx
    have h := ((A.mem_kept B _).mp hk).2
    rw [(A.mem_fiber _ _).mp hf] at h
    exact hs (h hi)

theorem local_letter {v : A.ambient} (hv : A.LocalOnly v) (i : ι) (hi : A.letter i) :
    A.batch (A.fiber i) ≤ centralizer D.action v := by
  have : Group.IsPerfect (A.batch (A.fiber i)) :=
    A.letter_perfect hi Finset.Subset.rfl (A.large _ hi)
  apply perfect_central
  have hfix : v ∈ (slots A.action).lock (A.fiber i) := by
    apply (lock_iff _).mpr
    intro x hx
    have h : A.letter (A.color x) := by rw [(A.mem_fiber _ _).mp hx]; exact hi
    exact ⟨hv x h,A.no_letter_base v h⟩
  exact fun _ hg => WreathAction.commute A.action A.ambient.subtype_injective
    ((inside_iff _ _ _).mp le_rfl) hg hfix

theorem local_central (hc : A.LocalCommutes D) {v : A.ambient} (hv : v ∈ A.complement B)
    (hl : A.LocalOnly v) : A.batch B ≤ centralizer D.action v := by
  apply A.batch_le
  · exact fun g hg h => (centralizer_iff D.action v g).mpr
      (hc _ _ (A.kept_disjoint B) g hg h v hv hl)
  · exact fun i hi => (A.batch_mono Finset.inter_subset_right).trans (A.local_letter D hl i hi)

theorem commutes (hc : A.LocalCommutes D) : D.Commutes (A.complement B) (A.batch B) := by
  intro g hg
  have h : A.complement B ≤ centralizer D.action g := by
    apply A.batch_le
    · exact fun v hv hl => centralizer_symm D.action v (A.local_central D B hc hv hl hg)
    intro i hi
    rcases A.kept_letter B i hi with he | hn
    · rw [he]
      intro v hv
      have h₁ := A.batch_mono (Finset.empty_subset B) hv
      have h₂ := A.batch_mono (Finset.empty_subset (A.kept B)) hv
      rw [A.common_one B h₁ h₂]
      exact Subgroup.one_mem _
    · have : Group.IsPerfect (A.batch (A.kept B ∩ A.fiber i)) :=
        A.letter_perfect hi Finset.inter_subset_right hn
      apply perfect_central
      exact fun v hv => (A.batch_commute B ⟨g,hg⟩
        ⟨v,A.batch_mono Finset.inter_subset_left hv⟩).symm
  exact fun v hv x => ((centralizer_iff _ _ _).mp (h hv) x).symm

def family (hc : A.LocalCommutes D) (t : ℕ) (bs : Set (Finset X))
    (h : ∀ I : Finset X, I.Nonempty → I.card ≤ t → ∃ B ∈ bs, I ⊆ B)
    (s : Scheme := .budget) : Family D A.action t where
  batches := bs
  covers := h
  Y := A.complement
  carry := A.carry
  commutes B _ := A.commutes D B hc
  scheme := s

end GI.Position.Batches.Mixed.Layout
