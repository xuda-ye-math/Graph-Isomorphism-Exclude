module

public import Isomorphism.LogSquared.StackRAM.Transition

@[expose] public section

/-!
# Concatenating paths with additive storage growth

The last unanswered question is returned directly. It is never
stored in the iterator and need not fit in its work bound.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.Stack

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Driver (frame)

variable {R : Rule} {b n m : ℕ} {x y z : Bits}

inductive Walk (R : Rule) (b : ℕ) : Bits → Bits → ℕ → Prop where
  | nil (x : Bits) : Walk R b x x 0
  | step {x y z : Bits} {n : ℕ} (tick : Tick R x y)
      (growth : y.headD false = false → y.length ≤ x.length + b)
      (rest : Walk R b y z n) : Walk R b x z (n+1)

theorem Walk.append (h : Walk R b x y n) (t : Walk R b y z m) :
    Walk R b x z (n+m) := by
  induction h with
  | nil => rwa [Nat.zero_add]
  | step a bound _ ih =>
    rw [Nat.succ_add]
    exact .step a bound (ih t)

structure Stream (R : Rule) (b : ℕ) (x z : Bits) (n : ℕ) (v : ℕ → Bits) : Prop where
  start : v 0 = x
  last : ∀ i, n ≤ i → v i = z
  step : ∀ i, (v i).headD false = false → Tick R (v i) (v (i+1))
  hold : ∀ i, (v i).headD false = true → v (i+1) = v i
  size : ∀ i, (v i).headD false = false → (v i).length ≤ x.length + n*b

theorem Walk.stream (h : Walk R b x z n) (done : z.headD false = true) :
    ∃ v, Stream R b x z n v := by
  induction h with
  | nil x =>
    exact ⟨fun _ => x,rfl,fun _ _ => rfl,fun _ he => by rw [done] at he; contradiction,
      fun _ _ => rfl,fun _ _ => Nat.le_add_right _ _⟩
  | @step x y z n t h tail ih =>
    obtain ⟨v,hv⟩ := ih done
    let u : ℕ → Bits | 0 => x | i+1 => v i
    refine ⟨u,rfl,?_,?_,?_,?_⟩
    · rintro (_|i) hi
      · omega
      exact hv.last i (by omega)
    · rintro (_|i) hi
      · change Tick R x (v 0)
        rwa [hv.start]
      exact hv.step i hi
    · rintro (_|i) hi
      · change x.headD false = true at hi
        rw [tick_live t] at hi
        contradiction
      exact hv.hold i hi
    · rintro (_|i) hi
      · exact Nat.le_add_right _ _
      have hy : y.headD false = false := by
        cases tail with
        | nil =>
          change (v i).headD false = false at hi
          rwa [hv.last i (Nat.zero_le _)] at hi
        | step a => exact tick_live a
      rw [Nat.succ_mul]
      exact (hv.size i hi).trans (by have := h hy; omega)

end GI.LogSquared.Feedback.Stack
end
