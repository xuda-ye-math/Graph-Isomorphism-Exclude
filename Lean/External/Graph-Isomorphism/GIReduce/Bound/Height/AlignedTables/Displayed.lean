module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.AlignedTables.Letters

@[expose] public section

/-!
# A natural stabilizer test for an arbitrary actual late subgroup

No transitivity hypothesis is needed on the common subgroup. In
each simple coordinate read by the residual, the price bound forces
a supported alternating subgroup with at least seven letters.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Height.Alignment Subgroup

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    (r : x.Row true) (h : x.Contains true) {t : ℕ}

theorem displayed (a : x.Orbit true r) (ht : 9 ≤ t)
    (e : x.T true r ≃* alternatingGroup (Fin t)) (i : Fin t) :
    ∃ p : Fin (F.markCount true), ∀ w : x.core true r h,
      w.val.val p = p ↔ (e (x.coordinate true r h a w)).val i = i := by
  obtain ⟨l,hl⟩ := F.inner_letter true a.val ht ((x.align true r a).trans e) i
  let p : F.Mark true := ⟨a.val,l⟩
  refine ⟨F.markNumber true p,?_⟩
  intro w
  obtain ⟨v,rfl⟩ := x.innerMap_onto true r h w
  rw [x.coordinate_apply]
  change (x.projection true).cut r (x.includePart true h v) (F.markNumber true p) = _ ↔ _
  rw [x.cut_apply true r _ p a.property,(F.markNumber true).injective.eq_iff]
  exact hl v.val

variable (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)

include h main estimates

theorem subgroup_visible (S : Subgroup (x.P true r)) :
    Visible ((x.P true r).subtype.comp S.subtype) (residual (x.cutoff r) S) := by
  have hw : residual (x.cutoff r) S ≤ (x.core true r h).comap S.subtype :=
    (residual.preserved_of_estimates main estimates S.subtype _).trans
      (comap_mono (residual.le (x.upper_at true r h (x.preserves main estimates true r _))))
  intro w hne
  obtain ⟨a,ha⟩ : ∃ a, x.coordinate true r h a (restrict S.subtype hw w) ≠ 1 := by
    by_contra! he
    exact hne (separates hw (x.homogeneous true r h) w he)
  obtain ⟨ht,hII⟩ := x.late_type r
  have h5 := (by decide : 5 ≤ 9).trans ht
  obtain ⟨e⟩ := (letters_mem h5).2
  let f := e.toMonoidHom.comp (x.coordinate true r h a)
  have hp : Paid (x.cutoff r + 1) f := by
    rw [cutoff,Nat.sub_add_cancel (x.parent_height true r)]
    exact (x.row_paid main estimates true r h a).equiv e (fun _ => rfl)
  have hn : f (restrict S.subtype hw w) ≠ 1 :=
    fun he => ha (e.injective (he.trans (map_one e).symm))
  obtain ⟨s,hs,he⟩ := Alignment.coordinate main estimates h5 (mt (typeI_alt h5 e).mpr hII)
    f (e.surjective.comp (x.coordinate_onto true r h a)) hp hw w hn
  refine visible_at w _ hn ((by decide : 4 ≤ 7).trans hs.lower) he ?_
  intro i
  obtain ⟨p,hp'⟩ := x.displayed r h a ht e i
  exact ⟨p,fun y => hp' (restrict S.subtype hw y)⟩

end GI.Faithful.Ordinary.Frame.RowSource
