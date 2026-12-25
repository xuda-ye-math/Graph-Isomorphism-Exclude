module

public import GIReduce.Bound.LogSquared.TerminalEntry.Gateway

@[expose] public section

/-!
# The invisible subgroup in a nested table scope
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
def relations (T : Hint d R μ) := Fibers.compress D.base (T.relations.map D.back)

theorem length (T : Hint d R μ) : (relations D T).length ≤ s^2 :=
  Fibers.compress_length ..

theorem exact_relations (T : Hint d R μ) (hi : μ.ker ≤ D.embed.range) :
    listGroup (relations D T) = (μ.comp D.embed).ker := by
  rw [relations,Fibers.compress_exact]
  have he : (T.relations.map D.back).map D.embed = T.relations := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro x hx
    have hm : x ∈ μ.ker := T.invisible ▸ (show x ∈ listGroup T.relations from Subgroup.subset_closure hx)
    obtain ⟨y,rfl⟩ := hi hm
    exact congrArg D.embed (D.inverse y)
  have hl : (listGroup (T.relations.map D.back)).map D.embed = μ.ker := by
    rw [← listGroup_map,he,T.invisible]
  ext x
  change x ∈ listGroup (T.relations.map D.back) ↔ D.embed x ∈ μ.ker
  rw [← hl]
  exact ⟨fun hx => ⟨x,hx,rfl⟩,fun ⟨_,ha,he⟩ => D.inverse.injective he ▸ ha⟩

theorem root : μ.ker ≤ (Scope.self R).embed.range := fun x _ => ⟨x,rfl⟩

end GI.LogSquared.Wide.VisibleTable
end
