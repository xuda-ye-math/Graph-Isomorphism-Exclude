module

public import Isomorphism.LogSquared.StackRAM.Descend

@[expose] public section

/-!
# From local scripts to the chronological external dialogue

The loop bound uses only the visit allowance and the supplied
prefix. No number or size of future external answers is an input.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.Stack

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Driver (frame)

variable {α : Type} {Γ : Formula.Context α} {R : α → Rule}
    {M n N : α → ℕ} {x y : α → Bits} {l : α → Script}

theorem Uniform.reindex (law : Uniform Γ R) {β : Type} (f : β → α) :
    Uniform (Γ.reindex f) (fun i => R (f i)) := by
  intro γ Δ g inc
  exact law (g := f ∘ g) ⟨inc.port,inc.value⟩

theorem root_target (y v : Bits) (b : Bool) :
    target y [] b v = stop (report y b v) := by
  cases b <;> rfl

theorem replay (law : Uniform Γ R) (hx : Word Γ x)
    (hM : Num Γ M) (hn : Num Γ N) (count : ∀ i, n i ≤ N i)
    (runs : ∀ i, Executes (R i) (M i) (x i) (y i) (l i) (n i)) :
    Plays Γ l y := by
  intro β f w v b seen hw
  have start := live_word (hx.reindex f) (Word.const _ []) hw (Word.const _ [])
  have room := ((Num.const _ 4).mul (hM.reindex f)).add (Num.const _ 2)
  have fuel := ((Num.const _ 2).mul (hn.reindex f)).add hw.length
  apply iterate (R := fun i => R (f i)) (law.reindex f) start (fun _ => rfl) fuel room
  intro i
  obtain ⟨t,path,paid⟩ := (runs (f i)).2 (seen i) [] (.inl rfl)
  rw [root_target] at path
  refine ⟨t,?_,path⟩
  change t ≤ 2*N (f i) + (w i).length
  have := count (f i)
  omega

end GI.LogSquared.Feedback.Stack
end
