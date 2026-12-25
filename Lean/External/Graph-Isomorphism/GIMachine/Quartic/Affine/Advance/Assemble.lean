module

public import GIMachine.Quartic.Affine.Advance.Cover
public import GIMachine.Quartic.Affine.Descent.View

@[expose] public section

/-!
# The two operations needed to unfold the centralizer stack
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

structure Assembles : Prop where
  finish : ∀ {α : Type} {Γ : Context α} {p d m a R : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    [∀ i, Nontrivial (M i).V]
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)},
    Data Γ u x → (∀ i, Descent.View (M i) (u i)) →
    ∀ he : ∀ i, IsField ((M i).action.intertwiners ⊤),
    ∀ K : ∀ i, (M i).NormalNode, PermList Γ (fun i => (K i).gens.map (u i)) →
    ∀ hs : ∀ i, (K i).group ≤ (M i).Scalars,
    Word Γ (fun i => packedCode (u i)
      (Frame.Packing.finish (a := a i) (R := R i) (he i) (hs i)))
  prepend : ∀ {α : Type} {Γ : Context α} {p d m a R : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    [∀ i, Nontrivial (M i).V]
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)},
    Data Γ u x → (∀ i, Descent.View (M i) (u i)) →
    ∀ he : ∀ i, IsField ((M i).action.intertwiners ⊤),
    ∀ (hs : ∀ i, (M i).action.Simple) {K : ∀ i, (M i).NormalNode}
      (A : ∀ i, (M i).Advance (K i) (a i) (R i))
      (B : ∀ i, (M i).Packing (A i).next (a i) (R i)),
    Word Γ (fun i => advanceCode (u i) (A i)) →
    Word Γ (fun i => packedCode (u i) (B i)) →
    Word Γ (fun i => packedCode (u i) (Frame.Packing.prepend (he i) (hs i) (A i) (B i)))

end GI.RAM.First.Quartic.Inflation.Affine.Principal
