module

public import Isomorphism.LogSquared.CoordinateRAM.TableEquations

@[expose] public section

/-! # Fixed-space and orbit construction from the two indexed tables -/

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


variable (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
    (hl : Num Γ (fun i => (table i).length))
    (act : TableAction Γ c b table ρ) (fixes : FixesItem Γ table items)
include hc hn hl act fixes

variable [∀ i, DecidableEq (K i)] (w : FormList Γ c b s)
    (hi : Num Γ (fun i => (items i).length))
include w hi

open GI.Faithful GI.RAM.First.Affine.Chart Submodule
variable {G J : α → Type} [∀ i, Group (G i)] [∀ i, Group (J i)]
    [∀ i, FiniteDimensional (K i) (V i)] [∀ i, Fintype (I i)] [∀ i, Finite (J i)]
    {m cap : α → ℕ} {π : ∀ i, G i →* J i} {u : ∀ i, G i →* Perm (m i)}
    {Q : ∀ i, ProjectiveRight (K i) (J i) (V i)} {gens : ∀ i, List (G i)}
    (hm : Num Γ m) (inv : InverseTable Γ c b π u Q)
    (hg : PermList Γ (fun i => (gens i).map (u i))) (hcap : Num Γ cap)
include hm inv hg hcap

theorem indexedOutput (hv : ∀ i, v i = List.ofFn (b i)) (μ : ∀ i, H i →* J i)
    (lift : ∀ i, Lifts (dualAction (Q i)) (μ i) (contra (ρ i)))
    (h : ∀ i, fixedSpan (ρ i) (I i) = ⊤) (hall : ∀ i, ∀ g, g ∈ table i)
    (hu : ∀ i, ∀ j, j ∈ items i) (hs : ∀ i, Spans (K i) (v i))
    (hf : ∀ i, Spans (K i) (s i))
    (hb : ∀ i, (μ i).range.index * Fintype.card (I i) ≤ cap i) :
    FormList Γ c b (fun i => fixedList (ρ i) (dualAction (Q i)) (table i) (items i)
      (hs i) (s i) ((gens i).map (π i)) (cap i)) := by
  have ev : FormList Γ c (fun i => (b i).dualBasis)
      (fun i => (v i).map (Dual.eval (K i) (V i))) :=
    (evalBasis (b := b) hc hn).transport fun i => by rw [hv i]
  have eqs := tableEquations (ρ := ρ) (table := table) (items := items) hc hn hl (@act) (@fixes)
  refine fixedOutput (ρ := ρ) (table := table) (items := items) (v := v)
    (π := π) (u := u) (Q := Q) (gens := gens)
    hc hn w ev hi ?_ hm (@inv) hg hcap μ lift h hall hu hs hf hb
  apply eqs.transport
  intro z
  rw [hv z.1]

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
