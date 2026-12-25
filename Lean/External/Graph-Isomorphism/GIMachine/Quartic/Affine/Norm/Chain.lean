module

public import GIMachine.Quartic.Affine.Norm.Roots
public import GIMachine.Quartic.Binary.Valuation

@[expose] public section

/-!
# A bounded root chain

Each state consists of one field unit. The number of iterations is
the valuation of the binary group order minus one. The chain follows
the specified fallback even for inputs without the intended order.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit.Visible

open Module GI.FiniteAlgebra Formula Elimination First.Image
open First.Quartic.Inflation.Solvable.Multiplicative

variable {α : Type} {Γ : Context α} {p e r : α → ℕ} [∀ a, Fact (p a).Prime]
    {L : α → Type} [∀ a, Field (L a)] [∀ a, DecidableEq (L a)] [∀ a, Finite (L a)]
    [∀ a, Algebra (ZMod (p a)) (L a)]
    {b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)} (h : Visible Γ b)
    (roots : BinomialRoots) (hr : Num Γ r) (prime : ∀ a, (r a).Prime)

private theorem root_step {H : Type} (next : H → Option H) (k : ℕ) (x : H) :
    rootSteps next (k+1) x =
      (next (rootSteps next k x)).getD (rootSteps next k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih ((next x).getD x)

include h roots hr prime

theorem primary {M : α → ℕ} (hM : Word Γ (fun a => Binary.code (M a))) :
    Word Γ (fun a => unitWord (b a) (primaryUnit (p a) (b a) (M a) (r a))) := by
  let u := fun a (i : ℕ) => rootSteps (unitRoot (p a) (b a) (r a)) i
    (primeUnit (p a) (b a) (r a))
  let v := fun a i => unitWord (b a) (u a i)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have step : Word Δ (fun z => v z.1 (z.2+1)) := by
    have prev : Word Δ (fun z => unitWord (b z.1) (u z.1 z.2)) := Word.input Δ none
    apply ((h.weaken inc).nextUnit roots (hr.weaken inc) (fun z => prime z.1)
      (fun z => u z.1 z.2) prev).congr
    intro z
    exact congrArg (unitWord (b z.1)) (root_step _ _ _).symm
  obtain ⟨_,hb,small⟩ := h.unitData.size
  have n := (Binary.exponentAt (Binary.ofNum hr) hM).sub (Num.const Γ 1)
  exact Word.iterate (v := v) (h.startUnit roots hr prime) n step hb (fun a _ _ => small a _)

end GI.RAM.Quartic.Nonunit.Visible
