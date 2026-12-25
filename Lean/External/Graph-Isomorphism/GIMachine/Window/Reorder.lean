module

public import GIMachine.Window.Compact.Program
public import GIMachine.WindowInput.Rename

@[expose] public section

/-!
# Reusing the two packet registers in opposite directions

The direct solver alternates its input and output registers between
the four phases. A static exchange of names has no execution cost.
-/

noncomputable section

namespace GI.RAM.Window

open GI.Faithful GI.Faithful.Window

def swapIO := Equiv.swap (0 : ℕ) 1

theorem vacant.swap {s : State} {k : ℕ} (h : vacant k s) : s.rename swapIO = s := by
  have he : s.reg ∘ swapIO.symm = s.reg := by
    funext i
    rw [Function.comp_apply]
    by_cases h₀ : i = 0
    · subst i
      exact (h 1 (.inl (by decide))).trans (h 0 (.inl (by decide))).symm
    by_cases h₁ : i = 1
    · subst i
      exact (h 0 (.inl (by decide))).trans (h 1 (.inl (by decide))).symm
    rw [swapIO,Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne h₀ h₁]
  rw [State.rename,he]

theorem swapped {s : State} {k : ℕ} (h : vacant k s) {u v : Bits} {p : Program} {c : ℕ}
    (hr : RunsTo p (s.set 0 u) (s.set 1 v) c) :
    RunsTo (p.rename swapIO) (s.set 1 u) (s.set 0 v) c := by
  have he := hr.rename swapIO
  rw [State.rename_set,State.rename_set,h.swap] at he
  exact he

theorem swapped_degree {s : State} {k : ℕ} (h : vacant k s)
    {u v : Bits} {p : Program} {c n : ℕ}
    (hr : RunsTo p (Compact.source s u n) (s.set 1 v) c) :
    RunsTo (p.rename swapIO) ((s.set 1 u).set 7 (ones n)) (s.set 0 v) c := by
  have he := hr.rename swapIO
  simp only [Compact.source,State.rename_set,h.swap] at he
  exact he

theorem vacant.retain {s : State} {k : ℕ} (h : vacant (k+1) s) (u : Bits) :
    vacant (k+1) (s.set 25 u) := by
  intro i hi
  rw [State.set_other _ (show i ≠ 25 by omega)]
  exact h i hi

theorem service_back (q : Task) (k n : ℕ) {s : State} (h : vacant (k+1) s) :
    RunsTo ((service (k+1)).rename swapIO) ((s.set 1 q.encode).set 25 (ones n))
      ((s.set 0 (q.respond (Bridge.algorithm.run q).1)).set 25 (ones n))
      (coefficient (k+1) * (charge q)^120) := by
  have ht := h.retain (ones n)
  have hr := swapped ht (service_actual q (k+1) ht)
  rw [set_order _ (show 1 < 25 by decide),set_order _ (show 0 < 25 by decide)] at hr
  exact hr

end GI.RAM.Window
