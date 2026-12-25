module

public import Isomorphism.LogSquared.CoordinateRAM.PolarMotion

@[expose] public section

/-! # Apply a transpose directly from the forward matrix entries -/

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

theorem dualRead (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
    (h : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      Read Δ (fun z => c (e z)) (fun z => b (e z)) (fun z => a (e z))) :
    Operates Γ c b (fun i => (a i).dualMap) := by
  intro β Δ e u y hy γ Θ l v j hj
  let m := fun z => n (e (l z))
  have d : Inclusion Θ (Θ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have t := chain u v
  have td := chain t d
  exact movedValue (b := fun z => b (e (l z))) (g := fun z => y (l z))
    (a := fun z => a (e (l z))) (hc.weaken t) (hn.weaken t)
    (h (Δ := Θ.bindFin m) (fun z => e (l z.1)) td) (hy.weaken v) j hj

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
