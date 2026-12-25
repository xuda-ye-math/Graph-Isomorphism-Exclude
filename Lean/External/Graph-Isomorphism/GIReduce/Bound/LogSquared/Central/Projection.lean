module

public import GIReduce.Bound.LogSquared.Central.Clamp
public import GIReduce.Bound.Ordinary.TopPrincipal.Batch

@[expose] public section

/-!
# Projecting exact homogeneous answers

The route recorded by a candidate need not itself be an exact match.
It agrees with such a match modulo the scalar kernel. This proves
both inclusions needed for the final digit procedure.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Affine.Frame
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}

namespace Clamp
open GI.FiniteAlgebra.Transport Equiv
variable [DecidableEq P] (C : Compact N r) (v w : N.V)
    (M : C.val.last.Grid) (hm : C.val.last.GoodGrid v w M)

abbrev projected : Tables.Grid C.val.Local :=
  ⟨C.val.last.reps.length,fun i j =>
    (M (i,j)).data.map (GeneratorCoset.project C.val.packed.map)⟩

include hm in
theorem cell (i j : C.val.last.Row) :
    Tables.entries (projected C M).cell i j = C.val.packed.map ''
      {g | C.val.last.child.action.act g (C.val.last.row v i) = C.val.last.row w j} := by
  rw [← hm i j]
  change answers ((M (i,j)).data.map _) = _
  cases (M (i,j)).data with
  | none => exact (Set.image_empty _).symm
  | some b => exact GeneratorCoset.project_correct _ _

include hm in
theorem rectangle : Rectangle (Tables.entries (projected C M).cell) := by
  intro j j' k k' g h t hg hh ht
  rw [cell C v w M hm] at hg hh ht ⊢
  obtain ⟨u,hu,rfl⟩ := hg
  obtain ⟨b,hb,rfl⟩ := hh
  obtain ⟨z,hz,rfl⟩ := ht
  exact ⟨u*b⁻¹*z,C.val.last.child.action.vectors.act_ternary hu hb hz,
    by rw [map_mul,map_mul,map_inv]⟩

def candidates : Set N.G := {g | ∀ j, (C.val.induce g).base j ∈
  Tables.entries (projected C M).cell j ((C.val.induce g).outer⁻¹ j)}

include hm in
theorem lower (hs : N.action.Simple) :
    {g | N.action.act g v = w} ⊆ candidates C M := by
  intro g hg j
  rw [cell C v w M hm]
  refine ⟨C.val.last.route j g,?_,rfl⟩
  change _ = C.val.last.row w ((C.val.last.outer.toPerm g)⁻¹ j)
  rw [C.val.last.outer.inv_toPerm_apply]
  exact (C.val.last.compare hs v w g).mpr hg j

include hm in
theorem upper : candidates C M ⊆ C.val.projective v w := by
  intro g hg
  apply (C.val.projective_iff v w g).mp
  intro j
  rw [C.val.grid_exact]
  have ht := hg j
  rw [cell C v w M hm] at ht
  exact Set.image_mono (C.val.last.child.vector_subset _ _) ht

end Clamp
end GI.LogSquared.Central
