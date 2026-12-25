module

public import Isomorphism.LogSquared.CoordinateRAM.FormStep
public import GIReduce.LogSquared.Coordinates.RoundStep

@[expose] public section

/-! # The computed projection is retained precisely when it has a nonzero row -/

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

def projection {r : ℕ} {F K V : Type} [Field F] [Fintype F] [Field K]
    [AddCommGroup V] [Module K V] {q : ℕ} [Fact q.Prime] [Algebra (ZMod q) F]
    (l : Dual (ZMod q) F) (τ : Full (r+1) F K V) : V → V :=
  project (Pair.ofFull τ).translation (coordinate (ι := Ix r) l) (fun _ => 1)

theorem passList (hc : Nonunit.Visible Γ c) (hn : Num Γ n) (w : FormList Γ c b s)
    (τ : ∀ i, Full (m i+1) (F i) (K i) (Dual (K i) (V i)))
    (h : Operates Γ c b (fun i => projection (l i) (τ i))) :
    FormList Γ c b (fun i => advance (l i) (τ i) (s i)) := by
  let f := fun i => projection (l i) (τ i)
  have v := w.map f (@h)
  exact w.retain v hc hn

def Projects (Γ : Context α) (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i))
    (l : ∀ i, Dual (ZMod (q i)) (F i))
    (ρ : ∀ i, SL(m i + 2,F i) →* (Dual (K i) (V i) ≃ₗ[K i] Dual (K i) (V i))) :=
  ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ (j : ∀ z, Fin (m (e z))) (r : β → ℕ), Num Δ (fun z => (j z).val) →
      (∀ z, r z + 1 + (j z).val = m (e z)) →
      ∀ τ : ∀ z, Full (r z+1) (F (e z)) (K (e z)) (Dual (K (e z)) (V (e z))),
        (∀ z, Carries (ρ (e z)) (j z).val (τ z)) →
        Operates Δ (fun z => c (e z)) (fun z => b (e z)) (fun z => projection (l (e z)) (τ z))

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
