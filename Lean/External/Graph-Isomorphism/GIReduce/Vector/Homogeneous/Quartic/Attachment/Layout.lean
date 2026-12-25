module

public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Chart
public import GIReduce.Abelian.Types.Ordinary.Quartic.OrbitConjugate
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Frame

@[expose] public section

/-!
# Bounded row slots on the synchronized chart

Fixed points are checked on the local coordinates before passing to
the quotient. The conjugation law follows from the transport of the
row kernels. These two facts supply the ordinary reentry geometry.
-/

noncomputable section

namespace GI.Abelian.Types.Projection.Rows

open GI.Abelian.Preliminary GI.Faithful

variable {G I : Type} [Group G] {H : Subgroup G} {m w : ℕ}
    {Q : Subgroup (Equiv.Perm (Fin m))} {p : Projection H Q}
    (S : p.Rows I) [Fintype I] [AttachmentOrder I] (T : G →* Equiv.Perm (Fin w))

namespace Roster

variable {S} (B : S.Roster) [DecidableEq I]

def layout : (B.chart T).Layout where
  owner := rowOwner (I := I) (m := m) (w := w)
  slots := withEmpty.comp (S.action.toPerm.comp (B.chart T).top)
  equivariant g y := by
    obtain ⟨z,rfl⟩ := (S.numberRows T).rangeRestrict_surjective g
    rw [B.chart_view,MonoidHom.comp_apply,MonoidHom.comp_apply,B.chart_top]
    exact S.numberRows_owner T z y
  trivial := by
    intro g hg
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.comp_apply,
      MonoidHom.mem_ker.mp hg,map_one,map_one]
  fixed _ := rfl

theorem bounded : (B.layout T).Bounded w m := by
  rintro (_|i)
  · exact (Ownership.top_size (rowNumbering I m w)).le.trans (le_max_right _ _)
  exact (Ownership.row_size (rowNumbering I m w) i).le.trans
    ((Nat.card_fin w).le.trans (le_max_left _ _))

variable [H.Normal] {K : I → Type} [∀ i, Group (K i)] (D : S.Factors K)
    (hs : D.Supported T) (hr : ∀ i, listGroup B.hidden = (D.project i).ker)

theorem pointwise (i : I) (x : (B.chart T).top.ker)
    (fix : ∀ y, (B.layout T).owner y = some i → (B.chart T).view.ρ.toPerm x.val y = y) :
    (B.valid T D hs hr).entry i x = 1 := by
  let q := chartDenote D.denote (S.numberRows T) (D.numberRows_denote T hs)
  let u := Direct.toKernel q D.top (B.chart T).top (B.valid T D hs hr).top
  obtain ⟨z,hz⟩ := (S.numberRows T).rangeRestrict_surjective x.val
  have ht : z ∈ S.outer.ker := by
    rw [MonoidHom.mem_ker,← B.chart_top T z,hz]
    exact x.property
  obtain ⟨f,hf⟩ := S.separately_range.ge ht
  subst z
  have he : u x = D.insert f := by
    apply Subtype.ext
    change q x.val = D.denote (S.separately f)
    rw [← hz]
    exact chartDenote_apply _ _ _ _
  change D.product (u x) i = 1
  rw [he,D.product_insert]
  apply hs
  apply S.numberRows_fixed T (S.separately f) i
  intro y hy
  have h := fix y hy
  rw [B.chart_view,← hz] at h
  exact h

theorem linked : (B.layout T).Linked (B.valid T D hs hr) :=
  ⟨B.pointwise T D hs hr,D.clip_conjugate (B.valid T D hs hr)⟩

theorem geometry (ht : ∀ i, Nontrivial (K i)) :
    (B.valid T D hs hr).plain_cut.Geometry (B.layout T) :=
  ⟨B.chart_view T,Nat.le_add_right _ _,B.linked T D hs hr,ht⟩

end Roster

end GI.Abelian.Types.Projection.Rows

