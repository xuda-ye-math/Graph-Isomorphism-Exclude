module

public import Isomorphism.LogSquared.LightRAM.RepairReturn
public import Isomorphism.LogSquared.LightRAM.Multiply

@[expose] public section

/-! # Identify the ordered cyclic rows on both sides of a restoration request -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination
open GI.RAM.Auxiliary.SingleExponential

namespace Repair

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows MulOpposite

section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {n m : ℕ}
    (b : Basis (Fin n) F V) (f : Fin m → V)

def tensorRows (j : Fin (m*n)) : End F V :=
  let z := finProdFinEquiv.symm j
  (b.coord z.2).smulRight (f z.1)

theorem orderedRows : ProjectiveRight.endRows b ((List.finRange m).map f) =
    (List.finRange (m*n)).map (tensorRows b f) := by
  rw [pairs]
  simp only [ProjectiveRight.endRows,List.flatMap_map,tensorRows,Equiv.symm_apply_apply]

end

namespace Patch

variable (t : Patch) (r : t.S)

abbrev left (j : Fin t.x.N.m) := op (t.x.N.a j) • t.x.N.x
abbrev right (j : Fin t.x.N.m) :=
  t.x.N.D.action.act (t.tail r)⁻¹ (op (t.x.N.a j) • t.x.N.y)

theorem source : (t.question r).source =
    (List.finRange (t.x.N.m*t.x.N.n)).map (tensorRows t.b t.left) := by
  change ProjectiveRight.endRows t.b t.rs = _
  rw [← orderedRows]
  unfold rs cyclicRows Coordinates.fromBasis
  rw [List.map_map]
  rfl

theorem target : (t.question r).target =
    (List.finRange (t.x.N.m*t.x.N.n)).map (tensorRows t.b (t.right r)) := by
  rw [t.equation,← orderedRows,ProjectiveRight.shiftedRows]
  unfold ts cyclicRows Coordinates.fromBasis
  rw [List.map_map,List.map_map]
  rfl

end Patch
end Repair

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
