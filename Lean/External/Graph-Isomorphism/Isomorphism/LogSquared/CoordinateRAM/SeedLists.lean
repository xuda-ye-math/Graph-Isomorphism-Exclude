module

public import Isomorphism.LogSquared.CoordinateRAM.JoinOrbits
public import GITheory.LogSquared.Classical.FixedList

@[expose] public section

/-! # Ordered fixed-space seeds from readable stabilizer equations -/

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

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
variable {H I : α → Type} [∀ i, Group (H i)] [∀ i, MulAction (H i) (I i)]
    [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (K i)]
    {ρ : ∀ i, H i →* (V i ≃ₗ[K i] V i)}
    {v : ∀ i, List (V i)} {table : ∀ i, List (H i)} {items : ∀ i, List (I i)}
    (hc : Nonunit.Visible Γ c) (hn : Num Γ n) (w : FormList Γ c b s)
    (hv : FormList Γ c (fun i => (b i).dualBasis)
      (fun i => (v i).map (Dual.eval (K i) (V i))))
    (hi : Num Γ (fun i => (items i).length))
    (ht : FormList (Γ.bindFin (fun i => (items i).length)) (fun z => c z.1)
      (fun z => (b z.1).dualBasis)
      (fun z => tests (ρ z.1) (table z.1) ((items z.1).get z.2) (v z.1)))
include hc hn w hv hi ht

theorem seedLists : FormList Γ c b
    (fun i => seeds (ρ i) (table i) (items i) (v i) (s i)) := by
  let l := fun i => (items i).length
  have u : Inclusion Γ (Γ.bindFin l) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  unfold seeds samples
  apply selectCovectors hc hn _ hv
  refine gatherForms items (fun i j =>
    GI.LogSquared.Classical.Twist.Data.solve (s i) (tests (ρ i) (table i) j (v i))) hn hi ?_
  exact solveAll (hc.weaken u) (hn.weaken u) (w.pull u) ht

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
