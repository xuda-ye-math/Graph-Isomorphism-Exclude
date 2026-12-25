module

public import GIReduce.LogSquared.Positions.TreeCutCornerProjective

@[expose] public section

/-!
# An aligned representative preserves the leading subspace in every factor
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra MulOpposite
variable {A F : Type} [Ring A] [Field F]
open GI.FiniteAlgebra.Transport Blocks.Sections
variable {G : Type} [Group G] [Algebra F A] (M : Layer A F G)
variable (h : Untwisted M) (g : G) (a : Aˣ) (ha : a.val • M.action.act g M.point ∈ bandFibre M)

include h ha in
theorem preserves_allowed (u : A) (hu : u ∈ allowed M) :
    u * a.val ∈ allowed M := by
  have hv := M.band.smul_mem u (show a.val • M.action.act g M.point - M.point ∈ M.band from ha)
  rw [smul_sub] at hv
  have hw := M.band.add_mem hv (show u • M.point ∈ M.band from hu)
  rw [sub_add_cancel,← mul_smul,← h g (u*a.val),← M.action.compatible] at hw
  obtain ⟨x,hx,he⟩ := (M.stable g).ge hw
  change (u * a.val) • M.point ∈ M.band
  rwa [← (M.action.act g).injective he]

variable (c : RingChart F (allowed M)) (i : Fin c.n)

include h ha in
theorem preserves_corner (u : frameEnd (c.b i)) (hu : u ∈ frameIdeal (c.b i)) :
    u * (c.π a.val i) ∈ frameIdeal (c.b i) := by
  rw [← c.corner,Ideal.mem_map_iff_of_surjective _ (component_onto c.π c.onto i)] at hu
  obtain ⟨v,hv,rfl⟩ := hu
  rw [← c.corner]
  have he := Ideal.mem_map_of_mem (componentMap c.π i)
    (preserves_allowed M h g a ha v hv)
  rw [map_mul] at he
  exact he

include h ha in
theorem preserves_first (x : (c.b i).R) : ((c.π a.val i).unop (x,0)).2 = 0 := by
  let b := c.b i
  let u : frameEnd b := op ((LinearMap.inl b.E b.R b.W).comp (LinearMap.fst b.E b.R b.W))
  have hu : u ∈ frameIdeal b := fun _ => rfl
  have hv := preserves_corner M h g a ha c i u hu
  exact hv (x,0)

end Cut

end Mixed
end GI.LogSquared.Positions
end

