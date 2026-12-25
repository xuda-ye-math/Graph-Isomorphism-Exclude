module

public import GIReduce.Bound.LogSquared.VisibleTable.Columns

@[expose] public section

/-!
# Extending the visible action by a joint label image
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VisibleTable
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal GI.LogSquared.Wide.TerminalEntry
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L} {T : Hint d R μ} (D : Scope R H)
    (h : Gateway T F c w u N) (fee : ℕ) (f : Inputs F c w u)
open GI.Tables.Fixed.Joint
variable {P : Type} [Group P] (E : Extension k H P) (ρ : RightAction P (Fin n))

theorem points_fixed :
    ((μ.prodMap (MonoidHom.id (E.labels ρ).group)).comp (E.scope ρ D).embed).ker ≤
      (E.points ρ).toPerm.ker := by
  intro g hg
  erw [Extension.points,RightAction.toPerm_ofPerm]
  exact MonoidHom.mem_ker.mpr (congrArg Subtype.val
    (show E.auxiliary ρ g = 1 from congrArg Prod.snd (MonoidHom.mem_ker.mp hg)))

theorem cells (a : Cells H m) (hv : Row.Rows (μ.comp D.embed).ker a) :
    Row.Rows ((μ.prodMap (MonoidHom.id (E.labels ρ).group)).comp (E.scope ρ D).embed).ker
      ((E.projection ρ D).cells a) := by
  intro i j g z hg hz
  rw [(E.projection ρ D).entry] at hg ⊢
  rw [map_mul]
  exact hv _ _ hg (MonoidHom.mem_ker.mpr (congrArg Prod.fst (MonoidHom.mem_ker.mp hz)))

theorem contains (hi : μ.ker ≤ D.embed.range)
    (hl : ∀ g ∈ (μ.comp D.embed).ker, ∃ x, E.first x = g ∧ ρ.toPerm x = 1) :
    (μ.prodMap (MonoidHom.id (E.labels ρ).group)).ker ≤ (E.scope ρ D).embed.range := by
  rintro ⟨g,z⟩ hg
  have he : (μ g,z) = (1,1) := MonoidHom.mem_ker.mp hg
  obtain ⟨a,rfl⟩ := hi (MonoidHom.mem_ker.mpr (congrArg Prod.fst he))
  obtain ⟨x,hx,hy⟩ := hl a (MonoidHom.mem_ker.mpr (congrArg Prod.fst he))
  refine ⟨E.send ρ x,Prod.ext (congrArg D.embed hx) ?_⟩
  exact (show ρ.toPerm.rangeRestrict x = (1 : (E.labels ρ).group) from
    Subtype.ext hy).trans (congrArg Prod.snd he).symm

end GI.LogSquared.Wide.VisibleTable
end
