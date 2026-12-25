module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryMatrix

@[expose] public section

/-! # Choose one projection and a basis for all admissible differences -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.RAM.Auxiliary.SingleExponential GI.Service
namespace Primary
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.Dispatch GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Operators
section
variable {p n : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (b : Basis (Fin n) (ZMod p) V) (x r : List V)

def choose : End (ZMod p) V :=
  ((BasisRAM.axes (basis b)).solve (BasisRAM.axes (productBasis (basis b) (basis b)))
    (requirements (BasisRAM.axes b) x r)
    (0,constraint (BasisRAM.axes b) (x ++ r) r 1)).getD 0

theorem choose_exact : Projects (rowSpan (ZMod p) r) (rowSpan (ZMod p) x) (choose b x r) := by
  let _ := Module.Finite.of_basis b
  obtain ⟨T,hT⟩ := Projects.exists_for (rowSpan (ZMod p) r) (rowSpan (ZMod p) x)
  exact (requirements_exact _ _ _ _).mp ((BasisRAM.axes (basis b)).solve_getD _ _ _
    ⟨T,(requirements_exact _ _ _ _).mpr hT⟩)

abbrev rows := Fiber.rows (BasisRAM.axes (basis b)) (BasisRAM.axes (basis b))
    (constraint (BasisRAM.axes b) x r) []

theorem rows_exact : rowSpan (ZMod p) (rows b x r) =
    window (rowSpan (ZMod p) x) (rowSpan (ZMod p) r) := by
  rw [rows,Fiber.span,show rowSpan (ZMod p) ([] : List (End (ZMod p) V)) = ⊥ by simp [rowSpan]]
  ext T
  exact constraint_ker _ _ _ T

end

variable {p n : α → ℕ} [∀ i, Fact (p i).Prime] {V : α → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
  {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
variable (h : BasisRAM.Shown Γ b) {x r : ∀ i, List (V i)}
    (hx : Word Γ (fun i => matrix (b i) (x i)))
    (hr : Word Γ (fun i => matrix (b i) (r i)))
include h hx hr

theorem projection : Word Γ (fun i => vector (basis (b i)) (choose (b i) (x i) (r i))) := by
  let l := fun i => x i ++ r i
  have hl := Elimination.append_rows hx hr
  have u := constraintMap h l x hl hx
  have v := constraintMap h l r hl hr
  have one : Word Γ (fun i => vector (basis (b i)) (1 : End (ZMod (p i)) (V i))) :=
    (BasisRAM.Map.identity h).packed
  exact (combine u v).preimage _
    (LinearizationRAM.Product.pair (Elimination.zero_row _ u.source.width) (v.apply _ one))

theorem constraints :
    Word Γ (fun i => matrix (basis (b i)) (rows (b i) (x i) (r i))) :=
  (constraintMap h x r hx hr).fiber (fun _ => []) (Word.const _ (Codec.nat.list.list.put []))
end Operators
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
