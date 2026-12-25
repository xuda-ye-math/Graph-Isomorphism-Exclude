module

public import GIReduce.Bound.LogSquared.OneSided.Relay

@[expose] public section

/-!
# Lifting independent invisible entries through a stabilizer embedding
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OneSided
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L}
variable (D : Scope R H) (hi : μ.ker ≤ D.embed.range)
    (q : WreathRequest k H)

include hi in
theorem rebase (hs : q.q ≤ d)
    (hl : (Wreath.map (Fin q.q) (μ.comp D.embed)).ker ≤ listGroup q.left.generators) :
    Eligible d μ (D.rebase q.overBase) := by
  refine ⟨hs,?_⟩
  change _ ≤ listGroup ((q.left.generators.map q.includeBase).map (D.sendWreath q.overBase))
  erw [listGroup_map (D.sendWreath q.overBase),listGroup_map q.includeBase]
  intro x hx
  obtain ⟨hb,ho⟩ := (Wreath.map_kernel _ _).mp hx
  have he (i : Fin q.q) : D.embed (D.back (x.base i).1) = (x.base i).1 := by
    have hm : (x.base i).1 ∈ μ.ker := MonoidHom.mem_ker.mpr (hb i)
    obtain ⟨z,hz⟩ := hi hm
    rw [← hz,D.inverse]
  let a : q.Source := ⟨fun i => D.back (x.base i).1,1⟩
  have ha : a ∈ (Wreath.map (Fin q.q) (μ.comp D.embed)).ker := by
    apply (Wreath.map_kernel _ _).mpr
    refine ⟨fun i => ?_,rfl⟩
    change μ (D.embed (D.back (x.base i).1)) = 1
    rw [he]
    exact hb i
  refine ⟨_,⟨a,hl ha,rfl⟩,?_⟩
  refine Wreath.ext ?_ ho.symm
  exact funext fun i => Prod.ext (he i) (Subtype.ext
    (Subsingleton.elim (α := Equiv.Perm (Fin 0)) _ _))

end GI.LogSquared.Wide.OneSided
end
