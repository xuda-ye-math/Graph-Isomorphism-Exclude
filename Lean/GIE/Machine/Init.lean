module

public import GIE.Machine.For

@[expose] public section

/-! # Starting a loop with a paid computation -/

namespace GIE.Machine

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels GI.LogSquared.Feedback

universe u v

variable {ι : Type u} {x y : ι → Bits} {N d m : ι → ℕ} {k : ℕ}

variable {s : ι → ℕ → Bits}

theorem Routine.started {b : ι → ℕ} (hm : Count x m) (init : Routine (k+1) d x (fun i => s i 0))
    (hb : Count x b) (bound : ∀ i j, j < m i → (s i j).length ≤ b i)
    (body : Routine (k+1) (fun z : Positions m => d z.1)
      (fun z => stage (x z.1) z.2.val (s z.1 z.2.val))
      (fun z => s z.1 (z.2.val+1))) :
    Routine k d x (fun i => s i (m i)) := by
  let y i := pair (x i) (s i 0)
  have first : Routine k d x y := init.call x (fun _ h => h) (fun _ h => h)
  have len : Paid (fun i => (y i).length) d (fun i => (x i).length) := by
    apply (Paid.input _ _).mono
    intro i
    simp only [y,pair_length]
    omega
  apply first.trans
  refine Routine.loop (s := s) (fun f w => hm f (readPair w).1)
    (fun _ w => (readPair w).2) (limited (hb.paid len) bound) (body.pre ?_)
  intro α Γ f w
  obtain ⟨j,p,a⟩ := readStage w
  exact makeStage (readPair p).1 j a

end GIE.Machine
