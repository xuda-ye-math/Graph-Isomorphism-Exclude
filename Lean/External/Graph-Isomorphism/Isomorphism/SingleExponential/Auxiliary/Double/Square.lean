module

public import Isomorphism.SingleExponential.Auxiliary.Double.Units
public import Isomorphism.SingleExponential.Auxiliary.Tests

@[expose] public section

/-!
# The square request sent by a span comparison

The projection endomorphisms use the output-major basis. The original
coefficient and the group both act by postcomposition. The second
coefficient acts by precomposition and has the opposite table.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed
open GI.Position.Batches RestoreRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

namespace Double

variable {p : ℕ} [Fact p.Prime] {G X V C : Type} [Group G] [DecidableEq G]
  [Fintype X] [DecidableEq X] [AddCommGroup V] [Module (ZMod p) V]
  [Ring C] [Algebra (ZMod p) C] [Module Cᵐᵒᵖ V] [IsScalarTower (ZMod p) Cᵐᵒᵖ V]
  (q : GI.Auxiliary.Input (ZMod p) G X V C)

def square (h : 0 < (Span.problem q).n) : Job where
  p := p
  F := ZMod p
  k := 1
  e := Base.prime p
  G := G
  X := X
  V := End (ZMod p) V
  A := C
  B := End (ZMod p) V
  q := Span.problem q
  positive := h

def reduction (s : Procedure) : Solver := by
  intro p _ G X _ _ _ _ V C _ _ _ _ _ _ q
  exact (Span.run q (Base.prime p) (fun h => s (square q h))).forget

end Double

namespace Job

variable (j : Job)

abbrev pad := Span.problem j.q
abbrev padded := End (ZMod j.p) j.V
abbrev side := j.q.n * j.q.n
abbrev coords := units j.q.b
abbrev value (v : j.padded) := Elimination.row j.coords.tests v
abbrev images (f : j.padded → j.padded) :=
  Elimination.rows j.coords.tests (j.coords.gens.map f)
abbrev post (g : j.G) := j.pad.P.D.action.act g
abbrev correctedColumn (i : Fin j.q.m) := j.images (fun v => op (j.q.a i) • v)
abbrev shiftedColumn (g : j.G) := j.images (j.post g)
abbrev firstUnit (r : Fin j.q.m) (i : Fin j.side) : j.padded :=
  op (j.q.a r) • unitsBasis j.q.b i

theorem first_unit (r : Fin j.q.m) (i : Fin j.side) :
    j.firstUnit r i = (j.q.b.coord i.modNat).smulRight (j.coefficient r i.divNat) := by
  apply LinearMap.ext
  intro v
  rw [firstUnit,RestoreRAM.unit_eq]
  change j.rep (op (j.q.a r)) (((j.q.b.coord i.modNat).smulRight (j.q.b i.divNat)) v) = _
  rw [LinearMap.smulRight_apply,map_smul,LinearMap.smulRight_apply]
  rfl

theorem post_unit (g : j.G) (i : Fin j.side) :
    j.post g (unitsBasis j.q.b i) =
      (j.q.b.coord i.modNat).smulRight (j.action g i.divNat) := by
  apply LinearMap.ext
  intro v
  rw [RestoreRAM.unit_eq]
  change j.q.D.action.act g (((j.q.b.coord i.modNat).smulRight (j.q.b i.divNat)) v) = _
  rw [LinearMap.smulRight_apply,map_smul,LinearMap.smulRight_apply]

variable (h : 0 < j.pad.n)

abbrev square := Double.square j.q h

theorem lifted (g : j.G) : (j.square h).lift g = j.shiftedColumn g :=
  Double.Base.matrix (unitsBasis j.q.b) (j.post g)

theorem first_column (i : Fin (j.q.m*1)) :
    (j.square h).left i = j.correctedColumn (i.cast (Nat.mul_one _)) := by
  let r := Double.Base.collapsed j.a i
  refine (Double.Base.matrix (unitsBasis j.q.b) (fun v => r • v)).trans ?_
  dsimp only [r]
  rw [Double.Base.at_index]
  rfl

theorem second_column (r : Fin (j.side*1)) :
    (j.square h).right r =
      j.images (fun y => y * unitsBasis j.q.b (r.cast (Nat.mul_one _))) := by
  let u := Double.Base.collapsed (rowEndBasis j.q.b) r
  refine (Double.Base.matrix (unitsBasis j.q.b) (fun v => u • v)).trans ?_
  dsimp only [u]
  rw [Double.Base.at_index]
  rfl

theorem vector_eq (v : j.padded) : (j.square h).vector v = j.value v :=
  congrArg (fun t => Elimination.row (p := j.p) (V := j.padded) t v) (Double.Base.tests (unitsBasis j.q.b))

end Job

end GI.RAM.Auxiliary.SingleExponential
