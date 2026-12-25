module

public import Isomorphism.LogSquared.CoordinateRAM.DualRoster
public import GIReduce.LogSquared.Coordinates.OrbitPaths

@[expose] public section

/-! # Read an entire ordered covector orbit with the specified search cap -/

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
open GI.LogSquared.Classical
variable [∀ i, DecidableEq (Dual (K i) (V i))]
    {s : ∀ i, List (G i)} {cap : α → ℕ}

theorem orbit (hc : Nonunit.Visible Γ c) (hn : Num Γ n) (hm : Num Γ m)
    (inv : InverseTable Γ c b π u Q) (hx : Entries Γ c b x)
    (ne : ∀ i, x i ≠ 0) (hs : PermList Γ (fun i => (s i).map (u i)))
    (hcap : Num Γ cap) (l : ∀ i, List (Dual (K i) (V i)))
    (hl : ∀ i, (l i).length ≤ cap i)
    (fs : ∀ i, List (Dual (K i) (Dual (K i) (V i)))) (sep : ∀ i, Spans (K i) (fs i))
    (he : ∀ i, readLines (dualAction (Q i)) (x i)
      (search (dualAction (Q i)) (fs i) (x i) ((s i).map (π i)) (cap i)) = l i) :
    FormList Γ c b l := by
  classical
  let r := fun i => paths (dualAction (Q i)) (π i) (s i) (x i) (cap i)
  have e (i) : (r i).map (fun g => (dualAction (Q i)).act (π i g) (x i)) = l i :=
    (orderedOrbit _ _ _ _ _ (fs i) (sep i) (ne i)).trans (he i)
  have bound (i) : (r i).length ≤ cap i := by
    have ht := hl i
    rw [← e i,List.length_map] at ht
    exact ht
  have h : PermList Γ (fun i => (r i).map (u i)) :=
    Seed.stages (fun i => (dualAction (Q i)).subspaces.comap (π i))
      (fun i => K i ∙ x i) u s hm hcap hs bound (dualMatches hc hn inv hx ne)
  exact (roster (s := r) hc hn hm inv hx h).transport e

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
