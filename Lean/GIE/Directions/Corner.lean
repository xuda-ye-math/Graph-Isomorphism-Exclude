module

public import GIE.Directions.Entries
public import Isomorphism.LogSquared.CoordinateRAM.CornerUnit

@[expose] public section

/-! # Pull a displayed rank-one matrix back through the algebra basis

This is the change of coordinates of GI CornerPlay.readUnit, with an
entire dual row in place of the single nonzero coefficient. -/

noncomputable section
set_option autoImplicit false
namespace GIE.Directions

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module GI.LogSquared.Coordinates.Native.Corners
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

variable {E V : α → Type} [∀ i, Field (E i)] [∀ i, Algebra (ZMod (p i)) (E i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (E i) (V i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (E i) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (End (E i) (V i))} (h : Nonunit.Visible Γ b)
    [∀ i, FiniteDimensional (E i) (V i)] [∀ i, Nontrivial (V i)]
    (dim : Num Γ (fun i => finrank (E i) (V i)))
    {k : α → ℕ} {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (E i)}
    (M : ScalarSpace Γ c (fun i => Coordinates.fromBasis (b i)))
    (t : ∀ i, (Slice.primitive (Coordinates.fromBasis (b i))).Column)


open GI.LogSquared.Coordinates.Native.TensorIndex

open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.LogSquared.Wide.Wire.CoordinatePlay.CornerPlay
include h dim M in
theorem corner (r : ∀ i, Fin (finrank (E i) (V i)))
    (hr : Num Γ (fun i => (r i).val))
    (f : ∀ i, Dual (E i) (V i))
    (hf : TensorPlay.Entries Γ c
      (fun i => (t i).orderedBasis (Coordinates.fromBasis (b i))) f) :
    Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests
      ((f i).smulRight ((t i).orderedBasis (Coordinates.fromBasis (b i)) (r i)))) := by
  let d := fun i => Coordinates.fromBasis (b i)
  let B := fun i => (t i).orderedBasis (d i)
  let F := fun i => matrixTests (c i) (B i) (d i)
  let l := fun i => (d i).gens
  let m := fun i => (l i).length
  let T := fun i => (LinearMap.id : End (ZMod (p i)) (End (E i) (V i)))
  have len : Num Γ (fun i => (F i).tests.length) := by
    have n : Num Γ (fun i => (List.finRange (finrank (E i) (V i))).length) :=
      dim.congr fun _ => List.length_finRange.symm
    exact (Spectral.probeLength M.field n).congr fun _ => (List.length_map _).symm
  have gens := all_rows (xs := l) (cs := fun i => (d i).tests) h.width h.basis
  have images := packed (h.liftFin m) (dim.liftFin m) (M.liftFin m)
    (fun z => t z.1) (fun z => (l z.1).get z.2) gens
  have mat := map_rows (l := l) (cs := fun i => (F i).tests) (fun i => ⇑(T i)) h.height images
  apply Nonunit.pull T F b h.prime len h.size mat (fun _ => Function.injective_id)
    (fun i => (f i).smulRight (B i (r i)))
  exact (matrix (b := B) (f := f) M.field dim hf r hr).congr fun i =>
    (TensorPlay.matrix_encoding (c i) (B i) (d i) ((f i).smulRight (B i (r i)))).symm

end GIE.Directions
end
