module

public import Isomorphism.LogSquared.CoordinateRAM.FormLoop

@[expose] public section

/-! # Apply a readable operation to the current list without reordering its rows -/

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

def Operates (Γ : Context α) (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i))
    (A : ∀ i, Dual (K i) (V i) → Dual (K i) (V i)) :=
  ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ y : ∀ z, Dual (K (e z)) (V (e z)),
      Entries Δ (fun z => c (e z)) (fun z => b (e z)) y →
      Entries Δ (fun z => c (e z)) (fun z => b (e z)) (fun z => A (e z) (y z))

theorem FormList.map (w : FormList Γ c b s)
    (A : ∀ i, Dual (K i) (V i) → Dual (K i) (V i))
    (v : Operates Γ c b A) : FormList Γ c b (fun i => (s i).map (A i)) := by
  let f := fun i (r : Fin (s i).length) => A i ((s i).get r)
  have g : Grid Γ c (fun i r j => f i r (b i j)) := by
    intro β Δ e u r j hr hj
    have t : Entries Δ (fun z => c (e z)) (fun z => b (e z))
        (fun z => (s (e z)).get (r z)) := by
      intro γ Θ l q x hx
      exact w.grid _ (chain u q) (fun i => r (l i)) x (hr.weaken q) hx
    exact v e u _ (@t) (Δ := Δ) id ⟨id,fun _ _ => rfl⟩ j hj
  apply (ofFunction f w.count (@g)).transport
  intro i
  exact List.ofFn_getElem_eq_map (s i) (A i)

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
