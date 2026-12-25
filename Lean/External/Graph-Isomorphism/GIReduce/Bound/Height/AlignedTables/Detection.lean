module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.AlignedTables.Action

@[expose] public section

/-!
# Stabilizer detection on both inputs of the independent comparison

The visible subgroup is precisely the residual removed by each
Boolean cut. The same description works on an original side and on
a smaller common subgroup.
-/

namespace GI.Faithful.Linked.Presented.Cuts

open GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (T : x.Cuts)

def Detected : Prop := ∀ i, Visible (x.realize i) (T.removed i)

end GI.Faithful.Linked.Presented.Cuts

namespace GI.Height.Alignment.Visible

variable {n j : ℕ} {Y : Type} [Group Y] [Finite Y] {P : Subgroup (Equiv.Perm (Fin n))}

theorem through (h : ∀ S : Subgroup P, Visible (P.subtype.comp S.subtype) (residual j S))
    (f : Y →* P) (hf : Function.Injective f) (ρ : Y →* Equiv.Perm (Fin n))
    (he : ∀ y, ρ y = (f y).val) :
    Visible ρ (residual j Y) := by
  have hv := (h f.range).pullback f.rangeRestrict
    (fun _ _ hx => hf (congrArg Subtype.val hx))
    (residual.map f.rangeRestrict f.rangeRestrict_surjective j)
  exact hv.congr (fun w => (he w.val).symm)

end GI.Height.Alignment.Visible

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Height.Alignment GI.Faithful.Linked Subgroup

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (A : (x.presented true).Side) (ha : x.Aligned true A)
    (C : (x.presented true).Common)

noncomputable def sideCuts : A.presented.Cuts where
  select := x.selected A
  level := x.lateLevel
  flags q i := by
    apply Bool.eq_iff_iff.mpr
    rw [x.selected_iff A main estimates h ha,x.selected_iff A main estimates h ha]
    exact ((x.schedule main estimates h A ha).selected q i).symm
  stable q i := by
    rw [x.lateLevel_eq,x.lateLevel_eq]
    exact (x.schedule main estimates h A ha).stable q i

theorem side_detected : (x.sideCuts main estimates h A ha).Detected := by
  intro i
  unfold Presented.Cuts.removed
  split
  · change Visible _ (residual (x.lateLevel i) (A.presented.Source i))
    rw [x.lateLevel_eq]
    exact Visible.through (x.subgroup_visible i h main estimates)
      ((A.row i).subtype.comp (A.identify i).toMonoidHom)
      ((A.row i).subtype_injective.comp (A.identify i).injective) _ (A.realize i)
  exact Visible.bottom _

theorem common_detected : (x.commonCuts main estimates h A ha C).Detected := by
  intro i
  unfold Presented.Cuts.removed
  split
  · change Visible _ (residual (x.lateLevel i) (C.presented.Source i))
    rw [x.lateLevel_eq]
    let f := ((x.presented true).concrete i).toMonoidHom.comp (C.row i)
    have hf : Function.Injective f :=
      ((x.presented true).concrete i).injective.comp (C.row_injective i)
    exact Visible.through (x.subgroup_visible i h main estimates) f hf _ (C.realize i)
  exact Visible.bottom _

theorem selected_removed (i : x.Row true)
    (hs : (x.schedule main estimates h A ha).links.Selected i) :
    (x.sideCuts main estimates h A ha).removed i =
      (x.schedule main estimates h A ha).links.W i := by
  erw [Presented.Cuts.removed,ite_eq_left ((x.selected_iff A main estimates h ha i).mpr hs),
    Presented.Common.Inside.selected _ hs]
  exact congrArg (fun n => residual n (A.presented.Source i)) (x.lateLevel_eq i)

end GI.Faithful.Ordinary.Frame.RowSource
