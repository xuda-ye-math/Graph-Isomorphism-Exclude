module

public import Isomorphism.LogSquared.StackRAM.Transition
public import Isomorphism.First.Quartic.Ordinary.Layers.Options

@[expose] public section

/-!
# Dispatch by the single bit identifying the job family
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.Stack

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Driver (frame)

open GI.RAM.First.Image

def dispatch (R S : Rule) : Rule := fun x l y =>
  if x.headD false then S (x.drop 1) l y else R (x.drop 1) l y

variable {α : Type} {Γ : Formula.Context α} {R S : α → Rule}

theorem Uniform.dispatch (h : Uniform Γ R) (k : Uniform Γ S) :
    Uniform Γ (fun i => Stack.dispatch (R i) (S i)) := by
  intro β Δ g inc x l y ok hx
  have test : Num Δ (fun t => bit ((x t).headD false = true)) := by
    apply (hx.iteTop (Word.bit Δ true) (Word.const Δ [])).length.congr
    intro t
    cases (x t).headD false
    · exact (bit_false (by decide : ¬ false = true)).symm
    exact (bit_true (rfl : true = true)).symm
  have payload := hx.drop (Num.const Δ 1)
  apply Plays.ifTest test
  · intro γ f ht
    refine k (g := g ∘ f) ⟨inc.port,fun i t => inc.value i (f t)⟩
      _ _ _ ?_ (payload.reindex f)
    intro t
    have a := ok (f t)
    dsimp only [Stack.dispatch] at a
    rw [ite_eq_left (ht t)] at a
    exact a
  intro γ f ht
  refine h (g := g ∘ f) ⟨inc.port,fun i t => inc.value i (f t)⟩
    _ _ _ ?_ (payload.reindex f)
  intro t
  have a := ok (f t)
  dsimp only [Stack.dispatch] at a
  rw [ite_eq_right (ht t)] at a
  exact a

end GI.LogSquared.Feedback.Stack
end
