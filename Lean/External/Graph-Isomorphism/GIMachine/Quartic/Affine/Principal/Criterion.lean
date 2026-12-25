module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.Data
public import GIReduce.Vector.Affine.Principal.LayerSearch

@[expose] public section

/-!
# Detecting the scalar kernel by generator commutation

An operator is a commutant scalar precisely when it commutes with each
given generator. Testing the two products on the original spanning
vectors avoids constructing the full adjoint algebra for this test.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.FiniteAlgebra

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (M : GI.Vector.Affine.Frame.{0,0,0} p P d)

theorem image_iff (g y : M.G) :
    imageWord M g = imageWord M y ↔ M.action.act g = M.action.act y := by
  change Codec.nat.list.list.put ((M.coords.gens.map (M.action.act g)).map (values M.coords)) =
    Codec.nat.list.list.put ((M.coords.gens.map (M.action.act y)).map (values M.coords)) ↔ _
  rw [Codec.injective _ |>.eq_iff,List.map_map,List.map_map,List.map_inj_left]
  constructor
  · intro h
    apply LinearMap.ext
    intro v
    apply sub_eq_zero.mp
    exact M.coords.zero_of_gens (M.action.act g - M.action.act y)
      (fun t ht => sub_eq_zero.mpr (values_injective M.coords (h t ht))) v
  intro h
  rw [h]
  exact fun _ _ => rfl

theorem central_iff (g : M.G) :
    g ∈ M.Scalars ↔ ∀ j : Fin M.gens.length,
      imageWord M (g * M.gens.get j) = imageWord M (M.gens.get j * g) := by
  refine (M.scalar_iff g).trans ?_
  rw [M.action.intertwiners_iff]
  simp only [image_iff, M.action.act_mul_op, M.action.conjugate_fixed]
  constructor
  · exact fun h _ => h _ (Subgroup.mem_top _)
  intro h
  let S := M.action.onEnd.vectors.stabilizer (M.action.act g)
  have hS : listGroup M.gens ≤ S := by
    apply (Subgroup.closure_le _).mpr
    intro z hz
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hz
    exact (M.action.conjugate_fixed _ _).mpr (h j)
  rw [M.generated] at hS
  exact fun z hz => (M.action.conjugate_fixed _ _).mp (hS hz)

theorem scalar_criterion (l : List M.G) :
    M.adjointFrame.linearTest l = true ↔ ∀ i : Fin l.length, ∀ j : Fin M.gens.length,
      imageWord M (l.get i * M.gens.get j) = imageWord M (M.gens.get j * l.get i) := by
  rw [M.scalar_test]
  constructor
  · exact fun h i => (central_iff M _).mp (h (Subgroup.subset_closure (List.get_mem _ _)))
  intro h
  apply (Subgroup.closure_le _).mpr
  intro g hg
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
  exact (central_iff M _).mpr (h i)

end GI.RAM.First.Quartic.Inflation.Affine.Principal
