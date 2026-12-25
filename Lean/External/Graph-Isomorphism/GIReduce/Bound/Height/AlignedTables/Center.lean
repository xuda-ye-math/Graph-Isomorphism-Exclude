module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.AlignedTables.Residual

@[expose] public section

/-!
# Centerlessness on a possibly intransitive common row

A nontrivial residual reading must be a full alternating group on
a supported set. A central element has trivial image in every such
reading, and the original readings separate the residual.
-/

namespace GI.Height.Alignment

open Function Subgroup

variable {P T I : Type} [Group P] [Finite P] [Group T] {F S : Subgroup P} [F.Normal]
    {t j : ℕ} {p : I → F →* T}

theorem row_centerless (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t) (e : T ≃* alternatingGroup (Fin t))
    (r : Proper.Row p) (hu : At j (P ⧸ F)) (hp : ∀ i, Paid (j+1) (p i))
    (S : Subgroup P) : center (residual j S) = ⊥ := by
  have hw : residual j S ≤ F.comap S.subtype :=
    (residual.preserved_of_estimates main estimates S.subtype j).trans
      (comap_mono (residual.le hu))
  apply bot_unique
  intro z hz
  apply mem_bot.mpr
  apply separates hw r
  intro i
  by_contra hn
  let v := e.toMonoidHom.comp (p i)
  have hv : Paid (j+1) v := (hp i).equiv e (fun _ => rfl)
  have hx : v (restrict S.subtype hw z) ≠ 1 := fun h =>
    hn (e.injective (h.trans (map_one e).symm))
  obtain ⟨a,hs,he⟩ := coordinate main estimates ht hII v (e.surjective.comp (r.onto i)) hv hw z hx
  let q := v.comp (restrict S.subtype hw)
  let f := (MulEquiv.subgroupCongr he).trans (GI.Alternating.onLettersEquiv a rfl)
  have h5 : 5 ≤ Nat.card (Fin a.card) := by
    rw [Nat.card_fin]
    exact (by decide : 5 ≤ 7).trans hs.lower
  have := alternatingGroup.isSimpleGroup h5
  have := GI.Alternating.perfect h5
  have : IsSimpleGroup q.range := f.isSimpleGroup
  have : Group.IsPerfect q.range :=
    Group.IsPerfect.ofSurjective (f := f.symm.toMonoidHom) f.symm.surjective
  have hc : q.rangeRestrict z ∈ center q.range := by
    apply mem_center_iff.mpr
    intro y
    obtain ⟨x,rfl⟩ := q.rangeRestrict_surjective y
    rw [← map_mul,← map_mul,mem_center_iff.mp hz x]
  rw [Simple.center_bot,mem_bot] at hc
  exact hx (congrArg Subtype.val hc)

variable {D A : Type} [Group D] [Finite D] [Group A] [Finite A]

theorem center_pullback (f : D →* A) (hf : Injective f) (hs : Surjective f)
    (h : center (residual j A) = ⊥) : center (residual j D) = ⊥ := by
  apply bot_unique
  intro x hx
  let y : residual j A := ⟨f x.val,residual.forward f hs j x.property⟩
  have hy : y ∈ center (residual j A) := by
    apply mem_center_iff.mpr
    rintro ⟨z,hz⟩
    rw [← residual.map f hs j] at hz
    obtain ⟨v,hv,rfl⟩ := hz
    apply Subtype.ext
    change f v * f x.val = f x.val * f v
    rw [← map_mul,← map_mul]
    exact congrArg f (congrArg Subtype.val (mem_center_iff.mp hx ⟨v,hv⟩))
  rw [h,mem_bot] at hy
  exact mem_bot.mpr (Subtype.ext (hf ((congrArg Subtype.val hy).trans (map_one f).symm)))

theorem residual_injective_le
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (f : D →* A) (j : ℕ) :
    residual j D ≤ (residual j A).comap f := by
  have h := (residual.forward f.rangeRestrict f.rangeRestrict_surjective j).trans
    (comap_mono (residual.preserved_of_estimates main estimates f.range.subtype j))
  exact h

namespace Links

variable {K : Type} [Group K] {R : I → Type} [∀ i, Group (R i)] [∀ i, Finite (R i)]
    (L : Links K R) (level : I → ℕ) {Φ : ℝ}

noncomputable def mainEquiv {i k : I} (he : (L.main i).ker = (L.main k).ker) :
    Main (L.W i) ≃* Main (L.W k) :=
  (QuotientGroup.quotientKerEquivOfSurjective _ (L.main_onto i)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq he).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (L.main_onto k)))

theorem level_eq (hb : ∀ i, (L.block i).Cost Φ)
    (hw : ∀ i, L.Selected i → L.W i = residual (level i) (R i))
    (hh : ∀ i, height (R i) ≤ level i + 1)
    (i : I) (hi : L.Selected i) (k : I) (he : (L.main i).ker = (L.main k).ker) :
    level i = level k := by
  have hp (u : I) (hs : L.Selected u) : height (Main (L.W u)) = level u + 1 := by
    have hle : height (Main (L.W u)) ≤ level u + 1 := (height.quotient (centralizer (L.W u : Set (R u)))).trans (hh u)
    have hne : ¬ height (R u) ≤ level u := by
      intro h
      exact hs.marked ((hw u hs).trans (residual.bot.mpr (height.le_iff.mp h)))
    have hu := (hb u).height hs.marked
    change height (R u) ≤ height (Main (L.W u)) at hu
    omega
  have h := height.congr (L.mainEquiv he)
  rw [hp i hi,hp k (hi.transfer he)] at h
  exact Nat.succ.inj h

end Links
end GI.Height.Alignment
