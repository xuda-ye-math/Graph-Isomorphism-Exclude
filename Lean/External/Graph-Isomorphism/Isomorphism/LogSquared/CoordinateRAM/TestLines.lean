module

public import Isomorphism.LogSquared.CoordinateRAM.DoubleIndex
public import Isomorphism.LogSquared.CoordinateRAM.LocalForm
public import GIReduce.LogSquared.Coordinates.SameLine

@[expose] public section

/-! # Decide line equality without choosing representatives in the scalar field -/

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

open GI.RAM.First.Image Submodule
variable {f g : ∀ i, Dual (K i) (V i)}

theorem Entries.weaken (hf : Entries Γ c b f)
    {β : Type} {Δ : Context β} {e : β → α} (u : Inclusion Γ Δ e) :
    Entries Δ (fun i => c (e i)) (fun i => b (e i)) (fun i => f (e i)) := by
  intro γ Θ l v
  exact hf _ (chain u v)

theorem testLines (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
    (hf : Entries Γ c b f) (hg : Entries Γ c b g)
    (hx : ∀ i, f i ≠ 0) (hy : ∀ i, g i ≠ 0) :
    Num Γ (fun i => bit (K i ∙ f i = K i ∙ g i)) := by
  let q := fun i r s => f i (b i r) * g i (b i s) = f i (b i s) * g i (b i r)
  refine (everyPair (q := q) hn ?_).congr fun i =>
    congrArg bit (propext (sameLine (b i) (f i) (g i) (hx i) (hy i)))
  intro β Δ e u r s hr hs
  exact determinant (hc.weaken u) (hf e u r hr) (hf e u s hs) (hg e u r hr) (hg e u s hs)

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
