module

public import GIReduce.Bound.LogSquared.OneSided.Restriction

@[expose] public section

/-!
# The active natural columns use only eligible requests
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OneSided
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L}
open GI.Tables.Fixed.Joint GI.Tables.Label GI.Tables.Label.Decode
variable (D : Scope R H) (y : Job s H) (hi : μ.ker ≤ D.embed.range)
    (hb : (μ.comp D.embed).ker ≤ y.B) (hg : GammaHat d L)
    (hd : 5 ≤ d) (hk : d ≤ k) (z : LettersFactor (Joint.Section.ofJob D y))
    (hx : 1 < y.degree)

include hb hg in
theorem width_bound :
    let x := Joint.Section.ofJob D y
    let Z := Labels.columns z (hd.trans hk) hx
    ∀ i, ((x.extension.layer Z.layer).children i).points.length ≤ d := by
  let x := Joint.Section.ofJob D y
  let A := Labels.column z (hd.trans hk) hx
  let : IsSimpleGroup (Alt z.v) := alternatingGroup.isSimpleGroup z.enough
  let : Group.IsPerfect (Alt z.v) := GI.Alternating.perfect z.enough
  intro _ _ i
  change ((Columns.layer (Column.projection x) A.layer).children i).points.length ≤ d
  obtain ⟨j,a,rfl⟩ := Columns.exists_tag (a := 2) (n := A.m) i
  apply (Columns.size (Column.projection x) A.layer j a).trans
  exact (Letters.short z.large (x.conjugation z.coordinates) a).trans
    (VisibleTable.letters D y hb hg z hd)

include hi hb hg in
theorem inner (r : Rates) (hc : Compatible y.source (entries y.c))
    (hv : Row.Rows (μ.comp D.embed).ker y.c) :
    let Z := Labels.columns z (hd.trans hk) hx
    let a := Builder.aligned y
    SoundAt d (μ.prodMap (MonoidHom.id Z.extra.group))
      (Z.inner (a.nested D) r ((by decide : 1 ≤ 5).trans (hd.trans hk)) (a.restricted D)) := by
  let x := Joint.Section.ofJob D y
  let a := Builder.aligned y
  let Z := Labels.columns z (hd.trans hk) hx
  let P := Z.projection (a.nested D)
  have hh := a.compatible D hc
  exact solve (Z.scope (a.nested D)) (Joint.internal r) Z.localInput
    (x.extension.restriction Z.labels) (VisibleTable.full D y hi hb z _ hx)
    (VisibleTable.points_fixed (a.nested D) x.extension Z.points)
    (width_bound D y hb hg hd hk z hx) (by exact ⟨_,_,rfl⟩)
    ((by decide : 1 ≤ 5).trans hd) hk _ (P.transitive _ _ x.transitive)
    (P.compatible _ _ hh)
    (VisibleTable.cells (a.nested D) x.extension Z.points _ (VisibleTable.rows D a hc hv))

end GI.LogSquared.Wide.OneSided
end
