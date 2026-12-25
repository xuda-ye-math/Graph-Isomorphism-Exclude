module

public import Isomorphism.LogSquared.CoordinateRAM.SeedLists

@[expose] public section

/-! # Produce the exact fixed-space output from equations and bounded orbits -/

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

open GI.Faithful GI.RAM.First.Affine.Chart Submodule
variable {G J : α → Type} [∀ i, Group (G i)] [∀ i, Group (J i)]
    [∀ i, FiniteDimensional (K i) (V i)] [∀ i, Fintype (I i)] [∀ i, Finite (J i)]
    {m cap : α → ℕ} {π : ∀ i, G i →* J i} {u : ∀ i, G i →* Perm (m i)}
    {Q : ∀ i, ProjectiveRight (K i) (J i) (V i)} {gens : ∀ i, List (G i)}
    (hm : Num Γ m) (inv : InverseTable Γ c b π u Q)
    (hg : PermList Γ (fun i => (gens i).map (u i))) (hcap : Num Γ cap)
include hm inv hg hcap

theorem fixedOutput (μ : ∀ i, H i →* J i)
    (hl : ∀ i, Lifts (dualAction (Q i)) (μ i) (contra (ρ i)))
    (h : ∀ i, fixedSpan (ρ i) (I i) = ⊤) (hall : ∀ i, ∀ g, g ∈ table i)
    (hu : ∀ i, ∀ j, j ∈ items i) (hs : ∀ i, Spans (K i) (v i))
    (hf : ∀ i, Spans (K i) (s i))
    (hb : ∀ i, (μ i).range.index * Fintype.card (I i) ≤ cap i) :
    FormList Γ c b (fun i => fixedList (ρ i) (dualAction (Q i)) (table i) (items i)
      (hs i) (s i) ((gens i).map (π i)) (cap i)) := by
  let _ : ∀ i, DecidableEq (Dual (K i) (V i)) := fun i => formEq (hs i)
  have hw := seedLists (ρ := ρ) (table := table) (items := items) (v := v) hc hn w hv hi ht
  refine orbitOutput (π := π) (u := u) (Q := Q) (gens := gens)
    (fs := fun i => (v i).map (Dual.eval (K i) (V i)))
    hc hn hm (@inv) hg hcap hw ?_ ?_
  · exact fun i => (hs i).image (Dual.eval (K i) (V i)) (bijective_dual_eval (K i) (V i)).2
  · intro i y hy
    have hx := (seeds_spec (ρ i) (hall i) (hu i) (hs i) (hf i) (h i)).2.2 y hy
    exact ⟨hx.1,(outer_cover _ (μ i) _ (hl i) hx.2).mono (hb i)⟩

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
