module

public import GIMachine.Quartic.Affine.Advance.Regular
public import GIMachine.Quartic.Affine.Advance.Comparison
public import GIMachine.Quartic.Affine.Advance.Finish

@[expose] public section

/-!
# Producing the exact step of an abelian layer

The regular image uses the factor ordering of the abstract algorithm.
Its rows suffice both to compute the new normal subgroup and to store
the quotient for the reverse packing traversal.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {K : ∀ a, (M a).NormalNode} {a R : α → ℕ}
    [∀ i, Nontrivial (M i).V]

theorem abelianStep (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))
    (he : ∀ i, IsField ((M i).action.intertwiners ⊤))
    (U : ∀ i, (M i).AbelianLayer (K i))
    (hk : PermList Γ (fun i => (K i).gens.map (u i)))
    (hl : PermList Γ (fun i => (U i).upper.gens.map (u i)))
    (hc : Num Γ (fun i => Frame.abelianCap (M i).dimension)) :
    Word Γ (fun i => advanceCode (u i)
      ((U i).advance (a := a i) (R := R i) (he i))) := by
  let L := fun i => (U i).upper
  let J := fun i => (M i).action.layerAlgebra (L i).group
  let T := fun i => J i ≃ₐ[ZMod (p i)] J i
  let _ : ∀ i, DecidableEq (T i) := fun i => Frame.decideAutomorphism (U i).algebraData
  let f : ∀ i, (M i).G →* T i := fun i => (M i).action.layerAction (L i).group
  obtain ⟨n,t⟩ := Regular.presentation (L := T) f (fun i => (M i).gens) u
    (fun i => (M i).generated) (fun i => (U i).action_size (he i)) h.degree hc h.perms
    (Regular.compare h (fun i => (v i).faithful) L hl)
  exact skipped h v (fun i => (U i).advance (a := a i) (R := R i) (he i)) hk n t
    (fun _ => rfl)

end GI.RAM.First.Quartic.Inflation.Affine.Principal
