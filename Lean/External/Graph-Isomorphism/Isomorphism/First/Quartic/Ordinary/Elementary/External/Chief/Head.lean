module

public import GIReduce.Vector.Affine.Quartic.Scan
public import GIMachine.Quartic.Affine.Nonprincipal.Scan

@[expose] public section

/-!
# The upper node returned by a single chief refinement

The input is the faithful ordered action, its ambient generators and
the two rows of subgroup generators. The head element is also available.
Only the refined upper generators must be produced here. The caller
handles inspection, search, iteration, and restart.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Chief

def Refines : Prop :=
  ∀ {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)},
    (∀ i, Descent.View (M i) (u i)) →
    Num Γ m → PermList Γ (fun i => (M i).gens.map (u i)) →
    ∀ (B : ∀ i, (M i).NormalNode) (z : ∀ i, (B i).Head),
    PermList Γ (fun i => (B i).gens.map (u i)) →
    PermList Γ (fun i => (z i).upper.gens.map (u i)) →
    Scan.Table Γ (fun i => u i (z i).seed) →
    PermList Γ (fun i => (refineHead (M i) (B i) (z i)).upper.gens.map (u i))

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
