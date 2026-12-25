module

public import Isomorphism.LogSquared.CoordinateRAM.ProjectPass

@[expose] public section

/-! # Read the selected seed by a fixed-length scan over the original representation -/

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

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open GI.LogSquared.Coordinates.Native.Descent GI.LogSquared.Coordinates.Native.Readout
open Matrix
open scoped MatrixGroups

variable {q m : α → ℕ} [∀ i, Fact (q i).Prime] {F : α → Type}
    [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, Algebra (ZMod (q i)) (F i)]
    [∀ i, DecidableEq (Dual (K i) (V i))]
    (l : ∀ i, Dual (ZMod (q i)) (F i))
    (ρ : ∀ i, SL(m i + 2,F i) →* (Dual (K i) (V i) ≃ₗ[K i] Dual (K i) (V i)))

theorem scanList (hc : Nonunit.Visible Γ c) (hn : Num Γ n) (hm : Num Γ m)
    (w : FormList Γ c b s) (h : Projects Γ c b l ρ) :
    FormList Γ c b (fun i => rows (ρ i) (l i) (s i) (m i)) := by
  refine sweep hc hn hm (fun i => rows (ρ i) (l i) (s i)) ?_ ?_ ?_
  · exact w.transport fun i => (beginning (l i) (GI.LogSquared.Coordinates.Native.Descent.original (ρ i)) (s i)).symm
  · intro i j _
    simp only [GI.LogSquared.Coordinates.Native.Descent.rows,rounds_length]
  intro β Δ e u j hj v
  choose r size τ carries eq using fun z => rowStep (ρ (e z)) (l (e z)) (s (e z)) (j z)
  apply FormList.transport _ (fun z => (eq z).symm)
  refine passList (fun z => l (e z)) (hc.weaken u) (hn.weaken u) v τ ?_
  intro γ Θ d t y hy δ Ξ a o k hk
  exact h e u j r hj size τ carries d t y (@hy) a o k hk

theorem scanValue (hc : Nonunit.Visible Γ c) (hn : Num Γ n) (hm : Num Γ m)
    (w : FormList Γ c b s) (h : Projects Γ c b l ρ) :
    Entries Γ c b (fun i => (vector (l i) (GI.LogSquared.Coordinates.Native.Readout.labels (m i)) (ρ i) (s i)).getD 0) := by
  simp only [GI.LogSquared.Coordinates.Native.Descent.selected]
  intro β Δ e u j hj
  exact (scanList l ρ hc hn hm w (@h)).firstValue hc hn e u j hj

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
