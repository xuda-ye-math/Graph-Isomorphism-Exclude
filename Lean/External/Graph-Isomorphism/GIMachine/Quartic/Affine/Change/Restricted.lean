module

public import GIMachine.Quartic.Affine.Change.Coordinates

@[expose] public section

/-!
# The lower packet on a returned subgroup

The restricted action uses exactly the generators of the returned
coset. The fields below remove the subtype wrappers without reordering
either list of generators. The target transport uses the inverse of
the returned representative.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Change

open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Formula
open GI.RAM.Quartic

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} (C : M.Cut)

theorem members_map {X : Type} (l : List M.G) (f : M.G → X) :
    (C.lower.restrict l).gens.map (fun g => f g.val) = l.map f := by
  have he : (C.lower.restrict l).gens.map (listGroup l).subtype = l := by
    change (Transport.asMembers (listGroup l) l rfl).map _ = _
    rw [Transport.asMembers,List.map_map]
    exact (List.attach_map_val (l := l) (f := id)).trans (List.map_id _)
  have hm := congrArg (List.map f) he
  erw [List.map_map] at hm
  exact hm

theorem restricted_images (l : List M.G) (g : listGroup l) :
    (images (C.lower.restrict l) g).map C.U.subtype = C.rows.map (M.action.act g.val) := by
  have hm := congrArg (List.map (M.action.act g.val))
    (Coordinates.innerRows_map C.rows C.U (le_refl _))
  erw [List.map_map] at hm
  erw [images,List.map_map]
  exact hm

def block (g : M.G) :=
  (C.rows.map (M.action.act g)).map (Elimination.values M.coords.tests)

theorem restricted_block (l : List M.G) (g : listGroup l) :
    (images (C.lower.restrict l) g).map (values (C.lower.restrict l).coords) = block C g.val := by
  let xs : List C.U := images (C.lower.restrict l) g
  have hm : xs.map (Elimination.values (M.coords.inside C.rows).tests) =
      (xs.map C.U.subtype).map (Elimination.values M.coords.tests) := by
    rw [List.map_map]
    exact List.map_congr_left (fun v _ => inside_values M.coords C.rows v)
  exact hm.trans (congrArg (List.map (Elimination.values M.coords.tests)) (restricted_images C l g))

theorem tensor (l : List M.G) :
    matrices (C.lower.restrict l) = Codec.nat.list.list.list.put (l.map (block C)) := by
  unfold matrices
  apply congrArg Codec.nat.list.list.list.put
  exact (List.map_congr_left fun g _ => restricted_block C l g).trans (members_map C l (block C))

variable (x : Job M) (b : GeneratorCoset M.G) (hb : b.solutions = (x.quotient C).solutions)

theorem restricted_offsets :
    Elimination.rows (C.lower.restrict b.generators).coords.tests
      ((C.lower.restrict b.generators).gens.map (x.residual C b hb).f) =
    Elimination.rows M.coords.tests (b.generators.map x.f) := by
  change Elimination.rows (M.coords.inside C.rows).tests _ = _
  erw [inside_rows M.coords C.rows,List.map_map]
  exact congrArg (Elimination.rows M.coords.tests) (members_map C b.generators x.f)

theorem restricted_target :
    Elimination.row (C.lower.restrict b.generators).coords.tests (x.residual C b hb).target =
      Elimination.row M.coords.tests (M.action.act b.rep⁻¹ (x.target - x.f b.rep)) :=
  inside_row M.coords C.rows (x.residual C b hb).target

end GI.RAM.First.Quartic.Inflation.Affine.Change
