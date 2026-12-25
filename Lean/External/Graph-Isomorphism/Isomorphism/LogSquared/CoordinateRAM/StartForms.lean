module

public import Isomorphism.LogSquared.CoordinateRAM.ProjectStages

@[expose] public section

/-! # Start the projection scan on the dual of the recovered basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

open GI.LogSquared.Coordinates.Native.TensorIndex
variable {k : α → ℕ} {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    {a : ∀ i, V i ≃ₗ[K i] V i}

open GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation.Affine
variable {s t : ∀ i, List (Dual (K i) (V i))}
    {x : ∀ i, Dual (K i) (V i)}

theorem startingForms (hc : Nonunit.Visible Γ c) (hn : Num Γ n) :
    FormList Γ c b (fun i => List.ofFn (b i).dualBasis) := by
  apply ofFunction (fun i => (b i).dualBasis) hn
  intro β Δ e u r j hr hj
  apply (Word.iteEq hj hr (hc.weaken u).one (hc.weaken u).zero).congr
  intro z
  dsimp only
  rw [Basis.dualBasis_apply_self]
  by_cases h : j z = r z
  · rw [ite_eq_left h,ite_eq_left (congrArg Fin.val h)]
  · rw [ite_eq_right h,ite_eq_right (fun he => h (Fin.ext he))]

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
