module

public import Isomorphism.LogSquared.CoordinateRAM.TestLines
public import GITheory.LogSquared.Classical.Dual
public import GIMachine.First.Affine.Chart.Seed.Stages

@[expose] public section

/-! # Evaluate the contragredient using the true inverse of the chosen matrix -/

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

open GI.LogSquared.Classical.Natural GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.RAM.First.Affine.Chart Submodule
variable {G J : α → Type} [∀ i, Group (G i)] [∀ i, Group (J i)]
    {m : α → ℕ} {π : ∀ i, G i →* J i} {u : ∀ i, G i →* Perm (m i)}
    {Q : ∀ i, ProjectiveRight (K i) (J i) (V i)}
    {x : ∀ i, Dual (K i) (V i)}

def InverseTable (Γ : Context α) (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i))
    (π : ∀ i, G i →* J i) (u : ∀ i, G i →* Perm (m i))
    (Q : ∀ i, ProjectiveRight (K i) (J i) (V i)) :=
  ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ g : ∀ z, G (e z), Scan.Table Δ (fun z => u (e z) (g z)) →
      Read Δ (fun z => c (e z)) (fun z => b (e z))
        (fun z => ((Q (e z)).act (π (e z) (g z))).symm)

theorem dualEntries (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
    (inv : InverseTable Γ c b π u Q) (hx : Entries Γ c b x)
    {β : Type} {Δ : Context β} (e : β → α) (v : Inclusion Γ Δ e)
    (g : ∀ z, G (e z)) (hg : Scan.Table Δ (fun z => u (e z) (g z))) :
    Entries Δ (fun z => c (e z)) (fun z => b (e z))
      (fun z => (dualAction (Q (e z))).act (π (e z) (g z)) (x (e z))) := by
  intro γ Θ l w r hr
  let h := chain v w
  let j := fun i => n (e (l i))
  have inc : Inclusion Θ (Θ.bindFin j) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply movedValue (b := fun i => b (e (l i))) (g := fun i => x (e (l i)))
    (a := fun i => ((Q (e (l i))).act (π (e (l i)) (g (l i)))).symm)
    (hc.weaken h) (hn.weaken h) _ (hx.weaken h) r hr
  exact inv _ (chain h inc) (fun i => g (l i.1)) (Word.weaken hg (chain w inc))

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
