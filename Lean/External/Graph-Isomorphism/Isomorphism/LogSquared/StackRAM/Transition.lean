module

public import Isomorphism.LogSquared.StackRAM.Move

@[expose] public section

/-!
# Replaying exactly one local prefix

The predicate records the mathematical jobs reached for a fixed
original input. The local circuit must work simultaneously for
every selection of such jobs in every extension of the context.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.Stack

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Driver (frame)

abbrev Rule := Bits → Script → Bits → Prop

def Uniform {α : Type} (Γ : Formula.Context α) (R : α → Rule) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {g : β → α}, Inclusion Γ Δ g →
    ∀ (x : β → Bits) (l : β → Script) (y : β → Bits),
      (∀ i, R (g i) (x i) (l i) (y i)) → Word Δ x → Plays Δ l y

def Tick (R : Rule) (a z : Bits) : Prop :=
  ∃ x h w s l y b v, R x l y ∧ Served l h b v ∧
    a = live x h w s ∧ z = move x h w s (report y b v)

variable {α : Type} {Γ : Formula.Context α} {R : α → Rule}

theorem tick_word (law : Uniform Γ R)
    {β : Type} {Δ : Formula.Context β} {g : β → α} (inc : Inclusion Γ Δ g)
    {a z : β → Bits} (tick : ∀ i, Tick (R (g i)) (a i) (z i)) (ha : Word Δ a) :
    Word Δ z := by
  choose x h w s l y b v ok seen init done using tick
  obtain ⟨hx,hh,hw,hs⟩ := read_live (ha.congr init)
  have out : Word Δ (fun i => report (y i) (b i) (v i)) :=
    law inc x l y ok hx id seen hh
  exact (move_word hx hh hw hs out).congr fun i => (done i).symm

theorem live_length (x h w s : Bits) :
    (live x h w s).length = 4 + 2*x.length + 2*h.length + 2*w.length + s.length := by
  simp only [live,save,List.length_cons,List.length_append,Driver.frame_length]
  omega

theorem tick_live {R : Rule} {a z : Bits} (ht : Tick R a z) : a.headD false = false := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := ht
  rfl

end GI.LogSquared.Feedback.Stack
end
