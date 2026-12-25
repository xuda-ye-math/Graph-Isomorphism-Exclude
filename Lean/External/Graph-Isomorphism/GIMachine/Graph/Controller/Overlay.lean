module

public import GIMachine.Graph.Controller.Eligibility

@[expose] public section

/-!
# Merging a sparse reply into the assignment vector

Each of the two inputs is read-only during the pass. The program
prepends the selected fields to register 12 in decreasing position
order, then releases both old vectors and installs the new fields.
-/

namespace GI.RAM.GraphControl

open Gate GI.Graph.Greedy

variable {n table : ℕ} {s : State}

def grab (table : ℕ) : Program := .seq (copy 2 10 6) (access table 10 4 5)
def fetch (n : ℕ) := 19*vectorBound n n + 13*n + 15

theorem grab_run (hc : Scratch s) (ht : table = 0 ∨ table = 30) (h₁₀ : s.reg 10 = [])
    (v : Fin n → ℕ) (hv : ∀ i, v i ≤ n) (reg : s.reg table = (Codec.nat.vector n).put v)
    (x : Fin n) (hx : s.reg 2 = ones (x.val+1)) :
    RunsTo (grab table) s (s.set 10 (ones (v x))) (fetch n) := by
  have cp := copy_exec s (i := 2) (j := 10) (k := 6) (by decide) (by decide) (by decide) hc.spare
  rw [hx,h₁₀,List.append_nil,ones_length] at cp
  obtain ⟨xs,w,hx',eq⟩ := nat_field v x
  let t := s.set 10 (ones (x.val+1))
  have h : t.reg table = (Codec.nat.vector n).put v :=
    (State.set_other _ (by omega) _).trans reg
  have read : RunsTo (access table 10 4 5) t (t.set 10 (ones (v x)))
      (19 * (t.reg table).length + 11) := by
    exact access_exec t (by omega) (by omega) (by decide) (by decide) xs _ w
      (h.trans eq) (by rw [hx']; rfl) (by simp [t,hc.first]) (by simp [t,hc.second])
  rw [h, show t.set 10 (ones (v x)) = s.set 10 (ones (v x)) by simp [t]] at read
  exact (cp.within.seq read).mono (by have := vector_bound v hv; unfold fetch; omega)

def selectField : Program :=
  .seq (grab 0) (.branch (.empty 10) (grab 30) .skip)

def selectFee (n : ℕ) := 2*fetch n + 3

theorem selectField_run (hc : Scratch s) (h₁₀ : s.reg 10 = [])
    (v w : Fin n → ℕ) (hv : ∀ i, v i ≤ n) (hw : ∀ i, w i ≤ n)
    (left : s.reg 30 = (Codec.nat.vector n).put v)
    (right : s.reg 0 = (Codec.nat.vector n).put w) (x : Fin n)
    (hx : s.reg 2 = ones (x.val+1)) :
    RunsTo selectField s (s.set 10 (ones (overlay v w x))) (selectFee n) := by
  have read := grab_run hc (by decide) h₁₀ w hw right x hx
  by_cases eq : w x = 0
  · rw [eq,ones_zero,s.set_eq h₁₀] at read
    rw [overlay,ite_eq_left eq]
    have l := grab_run hc (by decide) h₁₀ v hv left x hx
    have branch := RunsTo.choose_yes (b := .empty 10) (q := .skip)
      (by simp [Test.eval,h₁₀]) l
    exact (read.seq branch).mono (by unfold selectFee; omega)
  · rw [overlay,ite_eq_right eq]
    have branch := RunsTo.choose_no (b := .empty 10) (p := grab 30)
      (s := s.set 10 (ones (w x)))
      (by apply Bool.eq_false_iff.mpr; intro e
          simp only [Test.eval,State.set_here,List.isEmpty_iff_length_eq_zero,ones_length] at e
          exact eq e)
      (Executes.skip _).within
    exact (read.seq branch).mono (by unfold selectFee; omega)

def emitField : Program := .seq selectField (prependUnary 10 12)
def emitFee (n : ℕ) := 1 + selectFee n + (5*n+3)

theorem overlay_bound (v w : Fin n → ℕ) (hv : ∀ i, v i ≤ n) (hw : ∀ i, w i ≤ n)
    (i : Fin n) : overlay v w i ≤ n := by
  unfold overlay
  split
  · exact hv i
  · exact hw i

theorem emitField_run (hc : Scratch s) (h₁₀ : s.reg 10 = [])
    (v w : Fin n → ℕ) (hv : ∀ i, v i ≤ n) (hw : ∀ i, w i ≤ n)
    (left : s.reg 30 = (Codec.nat.vector n).put v)
    (right : s.reg 0 = (Codec.nat.vector n).put w) :
    Writes s 2 12 emitField (fun i => Codec.nat.put (overlay v w i)) (emitFee n) := by
  intro i tail
  let u := (s.set 12 tail).set 2 (ones (i.val+1))
  have hu : Scratch u := (hc.set (i := 12) (by unfold external; decide) _).set
    (i := 2) (by unfold external; decide) _
  have he : u.reg 10 = [] := by simp [u,h₁₀]
  have read := selectField_run hu he v w hv hw (by simp [u,left]) (by simp [u,right]) i rfl
  have put := prependUnary_exec (u.set 10 (ones (overlay v w i)))
    (show 10 ≠ 12 by decide) _ (State.set_here ..)
  rw [State.set_set,u.set_eq he,State.set_other _ (show 12 ≠ 10 by decide),
    show u.reg 12 = tail by simp [u]] at put
  have step := read.seq put.within
  unfold u at step
  rw [State.swap_set _ (show 2 ≠ 12 by decide),State.set_set] at step
  exact step.mono (by have := overlay_bound v w hv hw i; unfold emitFee; omega)

end GI.RAM.GraphControl
