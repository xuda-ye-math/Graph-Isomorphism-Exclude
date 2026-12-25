module

public import Isomorphism.LogSquared.LightRAM.Evaluate
public import Isomorphism.LogSquared.LightRAM.Frame

@[expose] public section

/-! # Apply each coefficient of the acting algebra to an arbitrary vector -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}

namespace Job

variable (j : Job)

abbrev mult (i : Fin j.N.m) : Module.End j.B.F j.N.V :=
  Algebra.lsmul j.B.F j.B.F j.N.V (op (j.N.a i))

def inBasis (T : Module.End j.B.F j.N.V) :=
  j.N.b.equivFun.toLinearMap.comp (T.comp j.N.b.equivFun.symm.toLinearMap)

theorem inBasis_apply (T : Module.End j.B.F j.N.V) (v : j.N.V) :
    j.inBasis T (j.N.b.equivFun v) = j.N.b.equivFun (T v) := by
  change j.N.b.equivFun (T (j.N.b.equivFun.symm (j.N.b.equivFun v))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem inBasis_basis (T : Module.End j.B.F j.N.V) (i : Fin j.N.n) :
    j.inBasis T (Pi.basisFun j.B.F (Fin j.N.n) i) = j.N.b.equivFun (T (j.N.b i)) := by
  rw [← j.inBasis_apply T (j.N.b i)]
  exact congrArg (j.inBasis T) (by
    ext k
    simp [Pi.basisFun_apply,Pi.single_apply,eq_comm])

end Job

namespace Visible

variable (h : Visible aux Γ x)
include h

theorem multiply (j : ∀ i, Fin (x i).N.m) (hj : Num Γ (fun i => (j i).val))
    (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).vector (v i))) :
    Word Γ (fun i => (x i).vector (op ((x i).N.a (j i)) • v i)) := by
  have cols := Archive.Records.index (f := id) (n := fun i => (x i).N.m)
    (xs := fun i => (x i).columns) h.data.coefficientTable j hj
  have z := FrameRows.evaluate (fun i => (x i).inBasis ((x i).mult (j i)))
    h.field h.data.n h.data.n
  simp only [Job.inBasis_basis] at z
  apply (z cols (fun i => (x i).N.b.equivFun (v i)) hv).congr
  intro i
  rw [Job.inBasis_apply]
  rfl

end Visible

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
