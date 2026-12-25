module

public import GITheory.Group.Height.Alignment.Common

@[expose] public section

/-!
# Local tests for a missing support or missing assignment

A failed size or price test at one coordinate suffices for a unit
height saving. If an assignment on the selected letters is missing,
the linked case gives the full first-stage potential saving.
-/

namespace GI.Height.Alignment

open Subgroup

variable {P T I : Type} [Group P] [Finite P] [Group T]
    {F A : Subgroup P} {t s j : ℕ} {p : I → F →* T}
    {e : T ≃* alternatingGroup (Fin t)} {hw : residual j A ≤ F.comap A.subtype}
    {u : I → Finset (Fin t)}

/-- A supported assignment is realized by its unique element of the original
inner subgroup. In particular the entire product lies inside the row. -/
theorem Independent.membership [F.Normal] [Finite I] (b : Independent p e hw s u)
    (r : Proper.Row p) (x : F) :
    (∀ i, (e (p i x)).val.support ⊆ u i) ↔
      ∃ y : residual j A, y.val.val = x.val := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := b.realize (fun i => p i x) (fun i => GI.Alternating.mem_onLetters.mpr (h i))
    have he : restrict A.subtype hw y * x⁻¹ = 1 := by
      apply r.separate
      intro i
      rw [map_mul,map_inv,show p i (restrict A.subtype hw y) = p i x from hy i,mul_inv_cancel]
    exact ⟨y,congrArg Subtype.val (mul_inv_eq_one.mp he)⟩
  rintro ⟨y,hy⟩ i
  apply GI.Alternating.mem_onLetters.mp
  rw [← b.image,← show restrict A.subtype hw y = x from Subtype.ext hy]
  exact ⟨_,⟨y,rfl⟩,rfl⟩

variable [F.Normal] (main : CFSG.Factors) (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)
    (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t) (e : T ≃* alternatingGroup (Fin t))
    (r : Proper.Row p) (ha : Transitive A p)
    (hu : At j (P ⧸ F)) (hp : ∀ i, Paid (j+1) (p i))

include main estimates ht hII r ha hu hp

theorem absence (i : I)
    (hn : ∀ v : Finset (Fin t), 2^20*t < 2^20*v.card + t →
      ¬ GI.Alternating.onLetters v ≤ innerProjection A p e i) : height A ≤ j := by
  apply height.le_iff.mpr
  by_contra h
  have hw : residual j A ≤ F.comap A.subtype :=
    (residual.preserved_of_estimates main estimates A.subtype j).trans
      (comap_mono (residual.le hu))
  obtain ⟨s,u,b⟩ := supports main estimates ht hII e r ha hp hw h
  exact hn (u i) (by rw [b.card]; exact b.survives.large) (b.contained i)

theorem failed_test (i : I) [DecidablePred (· ∈ innerProjection A p e i)]
    (hn : ¬ Survives t (selected (innerProjection A p e i)).card) : height A ≤ j := by
  apply height.le_iff.mpr
  by_contra h
  have hw : residual j A ≤ F.comap A.subtype :=
    (residual.preserved_of_estimates main estimates A.subtype j).trans
      (comap_mono (residual.le hu))
  obtain ⟨s,u,b⟩ := supports main estimates ht hII e r ha hp hw h
  have ht' := Alternating.large ht hII
  rw [b.recover (by omega),b.card] at hn
  exact hn b.survives

variable [Finite I] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    {H : Type} [Group H] [Finite H]

theorem missing_assignment [∀ i, DecidablePred (· ∈ innerProjection A p e i)]
    (hc : centralizer (F : Set P) = ⊥)
    (hn : Nontrivial A) (hj : j+1 ≤ height H) (hm : mass P ≤ mass H)
    (v : I → T) (hv : ∀ i, (e (v i)).val.support ⊆ selected (innerProjection A p e i))
    (hbad : ¬ ∃ x : F, x.val ∈ A ∧ ∀ i, p i x = v i) :
    potential A + 1/32 ≤ potential H := by
  rcases alternative main estimates ht hII e r ha hc hu hp hn hj hm with h|⟨hw,s,u,b⟩
  · exact h
  have ht' := Alternating.large ht hII
  obtain ⟨w,hw'⟩ := b.realize v fun i => GI.Alternating.mem_onLetters.mpr (by
    rw [← b.toSupports.recover (by omega)]
    exact hv i)
  exact (hbad ⟨restrict A.subtype hw w,w.val.property,hw'⟩).elim

end GI.Height.Alignment
