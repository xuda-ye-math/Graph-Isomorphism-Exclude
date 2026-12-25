module

public import Isomorphism.LogSquared.CoordinateRAM.PointSampleMove

@[expose] public section

/-! # Recover the genuine action matrix in the native basis over the extension field -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open GI.Vector.Coordinates.Decompose.Effective GI.Vector.Affine
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace SampleChart
open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.FiniteAlgebra.ExtensionRows
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))


abbrev size (z : ChiefJob) (j : Index z) := finrank z.N.powerBase.K (rowSpace z j)
abbrev matrix (z : ChiefJob) (j : Index z) (g : stabilizerAt z j) :=
  LinearMap.toMatrixAlgEquiv (nativeBasis z j) (move z j g)

private theorem coeff_eq {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (a : Basis (Fin n) K V) (T : End K V) (r t : Fin n) :
    a.repr (T (a t)) r = LinearMap.toMatrixAlgEquiv a T r t := by
  rw [LinearMap.toMatrixAlgEquiv_apply]

include h hi

theorem entry (g : ∀ b, stabilizerAt (y b) (i b))
    (hg : Scan.Table Γ (fun b => rowAct (y b) (i b) (g b)))
    (r t : ∀ b, Fin (size (y b) (i b)))
    (hr : Num Γ (fun b => (r b).val)) (ht : Num Γ (fun b => (t b).val)) :
    Word Γ (fun b => Elimination.row (Coordinates.fromBasis (y b).D.scalarBasis).tests
      (matrix (y b) (i b) (g b) (r b) (t b))) := by
  obtain ⟨s,w⟩ := readProjectors y h i hi
  have k := measured h i s w
  let v := fun b => nativeBasis (y b) (i b) (t b)
  have hv := k.encode (v := v) (k.vector (r := t) ht)
  have moved := applyMove h i hi g hg v hv
  have c := k.decode (v := fun b => move (y b) (i b) (g b) (v b)) moved
  apply (k.coefficient (v := fun b => move (y b) (i b) (g b) (v b)) c (r := r) hr).congr
  intro b
  exact congrArg (Elimination.row (Coordinates.fromBasis (y b).D.scalarBasis).tests)
    (coeff_eq (nativeBasis (y b) (i b)) (move (y b) (i b) (g b)) (r b) (t b))

theorem actionMatrix (g : ∀ b, stabilizerAt (y b) (i b))
    (hg : Scan.Table Γ (fun b => rowAct (y b) (i b) (g b))) :
    Spectral.Table Γ (fun b => (y b).D.scalarBasis)
      (fun b => List.finRange (size (y b) (i b))) (fun b => matrix (y b) (i b) (g b)) := by
  have l : Num Γ (fun b => (List.finRange (size (y b) (i b))).length) :=
    (dimension h i hi).congr fun _ => List.length_finRange.symm
  apply Spectral.Table.make (h.data.scalarBasis (fun b => (y b).D)) l
  intro β Δ e inc r t hr ht
  exact entry (h.pull e inc) (fun z => i (e z)) (hi.weaken inc)
    (fun z => g (e z)) (Word.weaken hg inc) r t (Spectral.At.fin hr) (Spectral.At.fin ht)

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
