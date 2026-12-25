module

public import GIMachine.Graph.Controller.Breadth

@[expose] public section

/-!
# Writing the connected-component matrix

Row i is the entire membership vector of the component containing i.
This representation needs no choice of component labels.
-/

namespace GI.RAM.GraphControl

open Gate GI.Graph.Search

variable {n table len dst : ℕ} {r : Rows n} {s : State}

def appendMask (dst : ℕ) : Program := .seq (transfer 17 6) (transfer 6 dst)

theorem appendMask_exec (hd : 20 ≤ dst) (hc : s.reg 6 = []) (he : s.reg 17 = [])
    (word : Bits) :
    Executes (appendMask dst) (s.set 17 word) (s.set dst (word ++ s.reg dst))
      (10*word.length + 3) := by
  have save := transfer_exec _ (show 17 ≠ 6 by decide) word (State.set_here s 17 word)
  rw [State.set_set,s.set_eq he,State.set_other _ (by decide : 6 ≠ 17), hc, List.append_nil] at save
  have h := save.seq (transfer_exec _ (show 6 ≠ dst by omega) _ (State.set_here ..))
  rw [State.set_set, s.set_eq hc, List.reverse_reverse, State.set_other _ (by omega : dst ≠ 6),
    List.length_reverse] at h
  rw [show 10*word.length+3 = 1+(5*word.length+1)+(5*word.length+1) by omega]
  exact h

def matrixBody (table dst : ℕ) : Program := .seq (component table) (appendMask dst)
def matrix (table dst : ℕ) : Program := tabulate 7 9 6 (matrixBody table dst)
def matrixFee (n len : ℕ) := tableFee n (1 + componentFee n len + (10*n+3))

def componentRow (r : Rows n) (a : Fin n) : Bits := List.ofFn (marks r a n)
def componentMatrix (r : Rows n) : Bits := (List.ofFn (componentRow r)).flatten

theorem matrixBody_run (h : RowsAt s table r len) (hd : 20 ≤ dst)
    (h₃ : s.reg 3 = []) (h₁₇ : s.reg 17 = []) (h₁₈ : s.reg 18 = []) (h₁₉ : s.reg 19 = []) :
    Writes s 9 dst (matrixBody table dst) (componentRow r) (1 + componentFee n len + (10*n+3)) := by
  intro i tail
  let u := (s.set dst tail).set 9 (ones (i.val+1))
  have hu : RowsAt u table r len :=
    (h.set (i := dst) (by omega) _).set (i := 9) (by omega) _
  have zero (j : ℕ) (hj : j < 20) (hne : j ≠ 9) (e : s.reg j = []) :
      u.reg j = [] := by simp [u,hne,show j ≠ dst by omega,e]
  have hm := zero 17 (by decide) (by decide) h₁₇
  have reach := component_run hu i rfl (zero 3 (by decide) (by decide) h₃) hm
    (zero 18 (by decide) (by decide) h₁₈) (zero 19 (by decide) (by decide) h₁₉)
  have emit := appendMask_exec hd hu.spare hm (List.ofFn (marks r i n))
  rw [List.length_ofFn, show u.reg dst = tail by simp [u,show dst ≠ 9 by omega]] at emit
  have h := reach.seq emit.within
  unfold u at h
  rw [State.swap_set _ (show 9 ≠ dst by omega), State.set_set] at h
  exact h

theorem matrix_run (h : RowsAt s table r len) (hd : 20 ≤ dst)
    (h₃ : s.reg 3 = []) (h₉ : s.reg 9 = [])
    (h₁₇ : s.reg 17 = []) (h₁₈ : s.reg 18 = []) (h₁₉ : s.reg 19 = []) :
    RunsTo (matrix table dst) s (s.set dst (componentMatrix r ++ s.reg dst)) (matrixFee n len) :=
  tabulate_run (matrixBody_run h hd h₃ h₁₇ h₁₈ h₁₉) h.order h₉ h.spare
    (by decide) (by decide) (by decide) (by omega)

end GI.RAM.GraphControl
