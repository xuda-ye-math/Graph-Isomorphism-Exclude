module

public import Isomorphism.LogSquared.CoordinateRAM.GuardedForms

@[expose] public section

/-! # Build all equations in stabilizer order directly from indexed group actions -/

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
    [∀ i, DecidableEq (I i)]
    {ρ : ∀ i, H i →* (V i ≃ₗ[K i] V i)}
    {v : ∀ i, List (V i)} {table : ∀ i, List (H i)} {items : ∀ i, List (I i)}

def TableAction (Γ : Context α) (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i)) (table : ∀ i, List (H i))
    (ρ : ∀ i, H i →* (V i ≃ₗ[K i] V i)) :=
  ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ j : ∀ z, Fin (table (e z)).length, Num Δ (fun z => (j z).val) →
      Read Δ (fun z => c (e z)) (fun z => b (e z))
        (fun z => ρ (e z) ((table (e z)).get (j z)))

def FixesItem (Γ : Context α) (table : ∀ i, List (H i)) (items : ∀ i, List (I i)) :=
  ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ (j : ∀ z, Fin (table (e z)).length) (r : ∀ z, Fin (items (e z)).length),
      Num Δ (fun z => (j z).val) → Num Δ (fun z => (r z).val) →
        Num Δ (fun z => bit ((table (e z)).get (j z) • (items (e z)).get (r z) =
          (items (e z)).get (r z)))

variable (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
    (hl : Num Γ (fun i => (table i).length))
    (act : TableAction Γ c b table ρ) (fixes : FixesItem Γ table items)
include hc hn hl act fixes

theorem tableEquations :
    FormList (Γ.bindFin (fun i => (items i).length)) (fun z => c z.1)
      (fun z => (b z.1).dualBasis)
      (fun z => tests (ρ z.1) (table z.1) ((items z.1).get z.2) (List.ofFn (b z.1))) := by
  let l := fun i => (items i).length
  let m := fun z : Σ i, Fin (l i) => (table z.1).length
  have u : Inclusion Γ (Γ.bindFin l) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have v : Inclusion (Γ.bindFin l) ((Γ.bindFin l).bindFin m) Sigma.fst :=
    ⟨some,fun _ _ => rfl⟩
  have t := chain u v
  let a := fun z : Σ y, Fin (m y) => ρ z.1.1 ((table z.1.1).get z.2)
  unfold GI.LogSquared.Classical.Twist.Data.tests
  refine gatherFilter (c := fun z => c z.1) (b := fun z => (b z.1).dualBasis)
    (fun z => table z.1)
    (fun z g => (List.ofFn (b z.1)).map (fun x =>
      Dual.eval (K z.1) (V z.1) (ρ z.1 g x - x)))
    (fun z g => decide (g • (items z.1).get z.2 = (items z.1).get z.2))
    (hn.weaken u) (hl.weaken u) ?_ ?_
  · apply differenceRows (b := fun z => b z.1.1) (a := a) (hc.weaken t) (hn.weaken t)
    intro β Δ e w r j hr hj
    exact act _ (chain t w) (fun z => (e z).2) ((Num.finIndex _ m).weaken w) r j hr hj
  · apply (fixes _ t Sigma.snd (fun z => z.1.2) (Num.finIndex _ m)
      ((Num.finIndex Γ l).weaken v)).congr
    intro z
    simp only [decide_eq_true_eq]

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
