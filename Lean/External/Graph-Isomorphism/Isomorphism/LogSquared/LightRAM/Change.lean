module

public import Isomorphism.LogSquared.LightRAM.Probes

@[expose] public section

/-! # Compute the unique local coordinates from an ambient image -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula GI.RAM.Quartic GI.FiniteAlgebra Module ExtensionRows
open GI.LogSquared.Wide.Wire.CoordinatePlay

namespace FrameRows

variable {α : Type} {Γ : Formula.Context α} {p n m k : α → ℕ} [∀ i, Fact (p i).Prime]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Algebra (ZMod (p i)) (F i)]
    {e : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (F i)}
    (f : ∀ i, (Fin (n i) → F i) →ₗ[F i] (Fin (m i) → F i))
    (hi : ∀ i, Function.Injective (f i)) (h : Nonunit.Visible Γ e) (hm : Num Γ m)
    (cols : Word Γ (fun i => Elimination.rows (tape (e i) (m i)).tests
      (List.ofFn fun j => f i (Pi.basisFun (F i) (Fin (n i)) j))))

include h hm cols

theorem chart : ScalarChart Γ e (fun i => pull (e i) (f i) (hi i))
    (fun i => Pi.basisFun (F i) (Fin (n i))) := by
  refine ⟨⟨h,?_,?_⟩,cols.congr fun i => (pull_basis (e i) (f i) (hi i)).symm⟩
  · apply (hm.mul h.size).congr
    intro i
    simp only [pull,List.length_map,tape,Coordinates.fromBasis,List.length_finRange]
  intro β Δ a inc c v hc hv
  simp only [pull_row,map_smul] at hv ⊢
  exact TowerReduction.smul (fun i => Pi.basisFun (F (a i)) (Fin (m (a i))))
    (h.weaken inc) (hm.weaken inc) c (fun i => f (a i) (v i)) hc hv

include hi in
theorem recover (v : ∀ i, Fin (n i) → F i)
    (hv : Word Γ (fun i => Elimination.row (tape (e i) (m i)).tests (f i (v i)))) :
    Word Γ (fun i => Elimination.row (tape (e i) (n i)).tests (v i)) :=
  (chart f hi h hm cols).encode (v := v) (hv.congr fun i =>
    (pull_row (e i) (f i) (hi i) (v i)).symm)

include hi in
theorem send (v : ∀ i, Fin (n i) → F i)
    (hv : Word Γ (fun i => Elimination.row (tape (e i) (n i)).tests (v i))) :
    Word Γ (fun i => Elimination.row (tape (e i) (m i)).tests (f i (v i))) :=
  ((chart f hi h hm cols).decode (v := v) hv).congr fun i => pull_row (e i) (f i) (hi i) (v i)

end FrameRows

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
