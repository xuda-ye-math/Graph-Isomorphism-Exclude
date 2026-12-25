module

public import Isomorphism.LogSquared.LightRAM.Multiply

@[expose] public section

/-! # Identify the stored vector with the native extension-field basis -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}
open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay

section

variable {p k n : ℕ} [Fact p.Prime] {F V : Type} [Field F] [Algebra (ZMod p) F]
    [AddCommGroup V] [Module F V] [Module (ZMod p) V] [IsScalarTower (ZMod p) F V]
    (b : Basis (Fin k) (ZMod p) F) (c : Basis (Fin n) F V)

theorem native_row (y : V) :
    Elimination.row (FrameRows.tape b n).tests (c.equivFun y) =
      Elimination.row (Coordinates.fromBasis (tower b c)).tests y := by
  simp only [Elimination.row,Elimination.values,FrameRows.tape,Coordinates.fromBasis,
    List.map_map,Function.comp_def,Basis.coord_apply]
  apply congrArg Codec.nat.list.put
  apply List.map_congr_left
  intro q _
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective q
  rw [tower_repr,tower_repr,Pi.basisFun_repr]
  rfl

end

namespace Visible

variable (h : Visible aux Γ x)
include h

theorem digit (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).vector (v i)))
    (r : ∀ i, Fin (x i).N.n) (hr : Num Γ (fun i => (r i).val)) :
    Word Γ (fun i => Elimination.row (Coordinates.fromBasis (x i).B.e).tests
      ((x i).N.b.repr (v i) (r i))) := by
  have a := TowerReduction.extract (b := fun i => (x i).B.e)
    (fun i => Pi.basisFun (x i).B.F (Fin (x i).N.n)) h.field.size
    (fun i => (x i).N.b.equivFun (v i)) hv r hr
  simp only [Pi.basisFun_repr] at a
  exact a

theorem basis (r : ∀ i, Fin (x i).N.n) (hr : Num Γ (fun i => (r i).val)) :
    Word Γ (fun i => (x i).vector ((x i).N.b (r i))) := by
  apply (TowerReduction.axis (fun i => Pi.basisFun (x i).B.F (Fin (x i).N.n))
    h.field h.data.n r hr).congr
  intro i
  apply congrArg (Elimination.row ((x i).probes (x i).N.n))
  ext k
  simp [Pi.basisFun_apply,Pi.single_apply,eq_comm]

end Visible

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
