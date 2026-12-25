module

public import GIReduce.Bound.LogSquared.VisibleTable.Power
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Prepare

@[expose] public section

/-!
# The root denominator survives passage to a parent stabilizer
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
variable (x : Aligned H) (hi : μ.ker ≤ D.embed.range)
    (hf : (μ.comp D.embed).ker ≤ x.source.toPerm.ker)

include hi hf in
theorem inside : μ.ker ≤ (x.nested D).embed.range := by
  intro g hg
  obtain ⟨a,rfl⟩ := hi hg
  have ha : a ∈ (μ.comp D.embed).ker := hg
  exact ⟨⟨a,(x.target.ker_iff_fixed a).mp (Row.parent_fixed x.p hf ha) x.a⟩,rfl⟩

include hf in
theorem fixed : (μ.comp (x.nested D).embed).ker ≤ x.action.toPerm.ker :=
  Row.child_fixed x.p x.a hf

theorem rows (hc : Compatible x.source (entries x.c))
    (hv : Row.Rows (μ.comp D.embed).ker x.c) :
    Row.Rows (μ.comp (x.nested D).embed).ker (x.restricted D) := by
  intro i j g z hg hz
  rw [x.restricted_iff D hc] at hg ⊢
  rw [Subgroup.coe_mul,mul_assoc]
  exact hv _ _ hg hz

end GI.LogSquared.Wide.VisibleTable
end
