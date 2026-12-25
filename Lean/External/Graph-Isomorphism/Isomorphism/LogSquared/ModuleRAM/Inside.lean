module

public import Isomorphism.LogSquared.ModuleRAM.Minimal

@[expose] public section

/-! # Reusing the ambient coordinates below a proper invariant cut -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.ModuleTest

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open scoped _root_.Classical

namespace Action
open GI.RAM.First.Quartic.Inflation.Affine.Change

variable (x : Action) (C : x.frame.Cut)

def inside : Action where
  p := x.p
  G := C.lower.G
  finite := x.finite
  V := C.lower.V
  gens := C.lower.gens
  generated := C.lower.generated
  linear := C.lower.action
  coords := C.lower.coords

theorem lift {w : Bits} (h : (x.inside C).Found w) : x.Found w := by
  obtain ⟨rs,hw,hl,hm⟩ := h
  refine ⟨rs.map C.U.subtype,hw.trans (inside_rows x.coords C.rows rs),?_,?_⟩
  · erw [List.length_map]
    exact hl.trans C.lower_width
  erw [Coordinates.rowSpan_image]
  exact lift_minimal x.linear C.stable _ hm

theorem lower_tensor :
    Affine.matrices (x.inside C).frame =
      Affine.matrices (C.lower.restrict x.frame.gens) := by
  rw [tensor]
  apply congrArg Codec.nat.list.list.list.put
  apply List.map_congr_left
  intro g _
  have hm := congrArg (List.map (x.linear.act g))
    (Coordinates.innerRows_map C.rows C.U (le_refl _))
  erw [List.map_map] at hm
  let xs : List C.U := Affine.images (x.inside C).frame g
  have he : xs.map C.U.subtype = C.rows.map (x.linear.act g) := by
    unfold xs Affine.images
    erw [List.map_map]
    exact hm
  have hv (xs : List C.U) : xs.map (Elimination.values (x.coords.inside C.rows).tests) =
      (xs.map C.U.subtype).map (Elimination.values x.coords.tests) := by
    erw [List.map_map]
    exact List.map_congr_left (fun v _ => inside_values x.coords C.rows v)
  exact (hv xs).trans (congrArg (List.map (Elimination.values x.coords.tests)) he)

theorem offsets :
    Elimination.rows (x.inside C).frame.coords.tests
      ((x.inside C).frame.gens.map (Affine.Principal.zeroJob (x.inside C).frame).f) =
    Elimination.rows x.frame.coords.tests
      (x.frame.gens.map (Affine.Principal.zeroJob x.frame).f) := by
  change Elimination.rows (x.coords.inside C.rows).tests _ = _
  erw [inside_rows x.coords C.rows,List.map_map]
  rfl

theorem zero :
    Elimination.row (x.inside C).frame.coords.tests (0 : (x.inside C).frame.V) =
      Elimination.row x.frame.coords.tests 0 :=
  inside_row x.coords C.rows 0

end Action

end GI.LogSquared.ModuleTest
end
