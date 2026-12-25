module

public import GIMachine.Graph.Controller.Expand

@[expose] public section

/-!
# Breadth-first traversal with a fixed counter

The round counter is data in register 19. No instruction depends
on the number of vertices or on the shape of the input graph.
-/

namespace GI.RAM.GraphControl

open Gate GI.Graph.Search

variable {n table len : ℕ} {s : State} {r : Rows n}

def rounds (table : ℕ) : Program :=
  .loop (.nonempty 19) (.seq (expand table) (.op (.pop 19)))

def search (table : ℕ) : Program := .seq writeSeed (rounds table)
def component (table : ℕ) : Program := .seq (copy 7 19 6) (search table)

def roundsFee (n len k : ℕ) := k * (expandFee n len+3) + 1
def searchFee (n len k : ℕ) := 1 + initFee n + roundsFee n len k
def componentFee (n len : ℕ) := 1 + (13*n+3) + searchFee n len n

theorem rounds_run (h : RowsAt s table r len) (a : Fin n) (i k : ℕ)
    (hc : s.reg 19 = ones k) (hm : s.reg 17 = List.ofFn (marks r a i))
    (h₃ : s.reg 3 = []) (h₁₈ : s.reg 18 = []) :
    RunsTo (rounds table) s ((s.set 19 []).set 17 (List.ofFn (marks r a (i+k))))
      (roundsFee n len k) := by
  induction k generalizing i s with
  | zero =>
    rw [s.set_eq (show s.reg 19 = [] from hc), Nat.add_zero, s.set_eq hm]
    exact (Executes.loop_stop (s := s) (b := .nonempty 19)
      (p := .seq (expand table) (.op (.pop 19))) (by simp [Test.eval,hc])).within
      |>.mono (by simp [roundsFee])
  | succ k ih =>
    have update := expand_run h _ hm h₃ h₁₈
    let mask := List.ofFn (marks r a (i+1))
    let u := s.set 17 mask
    have pop : Executes (.op (.pop 19)) u (u.set 19 (ones k)) 1 := by
      simpa [Op.apply,Op.cost,u,hc,ones_succ] using Executes.op u (.pop 19)
    have hu := ((h.set (i := 17) (by omega) mask).set (i := 19) (by omega) (ones k))
    have rest := ih hu (i+1) rfl (by simp [mask]) (by simp [h₃]) (by simp [h₁₈])
    have loop := RunsTo.loop_step (b := .nonempty 19) (by simp [Test.eval,hc,ones_succ])
      (update.seq pop.within) rest
    simp only [State.set_set, State.swap_set _ (show 17 ≠ 19 by decide),
      show i+1+k = i+(k+1) by omega] at loop
    exact loop.mono (by unfold roundsFee; rw [Nat.succ_mul]; omega)

theorem search_run (h : RowsAt s table r len) (a : Fin n) (ha : s.reg 9 = ones (a.val+1))
    (k : ℕ) (hc : s.reg 19 = ones k)
    (h₃ : s.reg 3 = []) (h₁₇ : s.reg 17 = []) (h₁₈ : s.reg 18 = []) :
    RunsTo (search table) s ((s.set 19 []).set 17 (List.ofFn (marks r a k)))
      (searchFee n len k) := by
  have first := writeSeed_run h a ha h₃ h₁₇
  have rest := rounds_run (h.set (i := 17) (by omega) (List.ofFn (seed a))) a 0 k
    (by simp [hc]) rfl (by simp [h₃]) (by simp [h₁₈])
  simp only [Nat.zero_add, State.swap_set _ (show 17 ≠ 19 by decide), State.set_set] at rest
  exact first.seq rest

theorem component_run (h : RowsAt s table r len) (a : Fin n) (ha : s.reg 9 = ones (a.val+1))
    (h₃ : s.reg 3 = []) (h₁₇ : s.reg 17 = []) (h₁₈ : s.reg 18 = []) (h₁₉ : s.reg 19 = []) :
    RunsTo (component table) s (s.set 17 (List.ofFn (marks r a n))) (componentFee n len) := by
  have cp := copy_exec s (i := 7) (j := 19) (k := 6)
    (by decide) (by decide) (by decide) h.spare
  rw [h.order, h₁₉, List.append_nil, ones_length] at cp
  have run := search_run (h.set (i := 19) (by omega) (ones n)) a (by simp [ha])
    n rfl (by simp [h₃]) (by simp [h₁₇]) (by simp [h₁₈])
  rw [State.set_set, s.set_eq h₁₉] at run
  exact cp.within.seq run

end GI.RAM.GraphControl
