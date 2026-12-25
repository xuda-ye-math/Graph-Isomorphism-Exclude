module

public import GIMachine.First.Atom.Strip.Iterate
public import GIMachine.Graph.Rooted.Formula.Substitution

@[expose] public section

/-! # Replay a bounded chain in reverse by recomputing its forward prefixes -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.RAM GI.RAM.Formula

namespace Chain
variable {α : Type} {Γ : Formula.Context α} {s t : α → ℕ → Bits} {N C B : α → ℕ}

structure Forward (Γ : Formula.Context α) (s : α → ℕ → Bits) (B : α → ℕ) : Prop where
  init : Word Γ (fun i => s i 0)
  bound : Num Γ B
  width : ∀ i k, (s i k).length ≤ B i
  step : ∀ {β : Type} {Δ : Formula.Context β} (f : β → α), Inclusion Γ Δ f →
    ∀ k : β → ℕ, Word Δ (fun i => s (f i) (k i)) → Word Δ (fun i => s (f i) (k i + 1))

theorem Forward.atStep (h : Forward Γ s B) {β : Type} {Δ : Formula.Context β}
    (f : β → α) (e : Inclusion Γ Δ f) (k : β → ℕ) (hk : Num Δ k) :
    Word Δ (fun i => s (f i) (k i)) := by
  apply Word.iterate (v := fun i => s (f i)) (h.init.weaken e) hk _ (h.bound.weaken e)
    (fun i z _ => h.width (f i) z)
  let Ω := (Δ.reindex (@Prod.fst β ℕ)).adjoin (fun z => s (f z.1) z.2)
  exact h.step (Δ := Ω) (fun z => f z.1) ⟨some ∘ e.port,fun i z => e.value i z.1⟩
    Prod.snd (Word.input Ω none)

theorem unwind (h : Forward Γ s B) (n : Num Γ N)
    (last : Word Γ (fun i => s i (N i)) → Word Γ (fun i => t i (N i)))
    (size : Num Γ C) (small : ∀ i k, (t i k).length ≤ C i)
    (back : ∀ {β : Type} {Δ : Formula.Context β} (f : β → α), Inclusion Γ Δ f →
      ∀ k : β → ℕ, Word Δ (fun i => s (f i) (k i)) → Word Δ (fun i => t (f i) (k i + 1)) →
        Word Δ (fun i => t (f i) (k i))) :
    Word Γ (fun i => t i 0) := by
  let y := fun i k => t i (N i - k)
  have z := last (h.atStep id ⟨id,fun _ _ => rfl⟩ N n)
  have a : Word Γ (fun i => y i (N i)) := by
    apply Word.iterateFin (v := y) z n _ size (fun i k _ => small i _)
    let Δ := (Γ.bindFin N).adjoin (fun z => y z.1 z.2.val)
    let e : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
    let j := fun z : Σ i, Fin (N i) => N z.1 - (z.2.val + 1)
    have step : Num Δ j := (n.weaken e).sub (((Num.finIndex Γ N).add (Num.const _ 1)).pull
      id some (fun _ _ => rfl))
    apply back Sigma.fst e j (h.atStep Sigma.fst e j step)
    apply (Word.input Δ none).congr
    intro z
    exact congrArg (t z.1) (show N z.1 - z.2.val = j z+1 by
      dsimp only [j]; have := z.2.isLt; omega)
  exact a.congr fun i => congrArg (t i) (Nat.sub_self _)

end Chain

end GI.LogSquared.CentralRAM
end
