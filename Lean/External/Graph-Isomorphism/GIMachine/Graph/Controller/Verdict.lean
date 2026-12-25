module

public import GIMachine.Graph.Controller.Commit

@[expose] public section

/-!
# Initialization and final output of the traversal

The all-zero vector is built by a unary loop. A second scan rejects
if it finds an unassigned vertex. On acceptance, the saved assignment
already has the permutation encoding, including its length header.
-/

namespace GI.RAM.GraphControl

open Gate

variable {n deg : ℕ} {r t : Rows n} {G H : SimpleGraph (Fin n)} {s : State}

theorem anchored_empty (hd : 31 ≤ deg) {i : ℕ} (hi : i < 14 ∧ i ≠ 7 ∨ i = 30) :
    (anchored deg r t).reg i = [] := by
  simp [anchored,profiled,withProfile,tables,loaded,State.initial,show i ≠ 29 by omega,
    show i ≠ 28 by omega,show i ≠ 27 by omega,show i ≠ 26 by omega,show i ≠ 25 by omega,
    show i ≠ 24 by omega,show i ≠ 21 by omega,show i ≠ 20 by omega,
    show i ≠ 15 by omega,show i ≠ 14 by omega,show i ≠ 7 by omega,show i ≠ deg by omega]

theorem anchored_scratch (hd : 31 ≤ deg) : Scratch (anchored deg r t) :=
  ⟨anchored_empty hd (by decide),anchored_empty hd (by decide),anchored_empty hd (by decide)⟩

def blank : Program := vector 22 30 .skip
def blankFee (n : ℕ) := vectorFee n 0 1

theorem blank_run (hd : 31 ≤ deg) (hr : Presents r G) (ht : Presents t H) :
    RunsTo blank (anchored deg r t)
      ((anchored deg r t).set 30 ((Codec.nat.vector n).put (fun _ => 0))) (blankFee n) := by
  have h := profiled_area (tables_area (deg := deg) (by omega) (loaded_left (by omega) hr ht))
  have ready : Area (anchored deg r t) 14 r (extent n) :=
    (h.set (i := 28) (by omega) _).set (i := 29) (by omega) _
  have zero : Counter 14 r (extent n) 22 .skip (fun _ => 0) 1 := by
    intro s hs i _
    rw [ones_zero,s.set_eq hs.accumulator]
    exact (Executes.skip s).within
  have b := vector_run ready (dst := 30) (cap := 0) (by decide) (.inl rfl)
    (anchored_empty hd (by decide)) _ zero (fun _ => le_rfl)
  rw [anchored_empty (i := 30) hd (by decide),List.append_nil] at b
  exact b

def filled : Gate := all 7 2 6 (negate (unassigned 2))
def verdict : Program :=
  filled (.seq (copy 30 1 6) (.op (.push 1 true))) (.op (.push 1 false))

def verdictFee (n : ℕ) := allCost n (unassignedFee n) + (13*vectorBound n n + 5)

theorem filled_spec (hc : Scratch s) (h₇ : s.reg 7 = ones n) (h₂ : s.reg 2 = [])
    (v : Fin n → ℕ) (hv : ∀ i, v i ≤ n) (reg : s.reg 30 = (Codec.nat.vector n).put v)
    (h₁₀ : s.reg 10 = []) :
    Holds filled s (decide (∀ i, v i ≠ 0)) (allCost n (unassignedFee n)) := by
  apply holds_all (fun i => v i ≠ 0) h₇ h₂ hc.spare (by decide) (by decide) (by decide)
  intro x
  rw [show decide (v x ≠ 0) = !decide (v x = 0) by simp]
  exact (unassigned_spec (hc.set (i := 2) (by unfold external; decide) (ones (x.val+1)))
    (key := 2) (by decide) v hv (by simp [reg]) (by simp [h₁₀]) x rfl).negate

theorem verdict_run (hc : Scratch s) (h₇ : s.reg 7 = ones n) (h₂ : s.reg 2 = [])
    (v : Fin n → ℕ) (hv : ∀ i, v i ≤ n) (reg : s.reg 30 = (Codec.nat.vector n).put v)
    (h₁₀ : s.reg 10 = []) (h₁ : s.reg 1 = []) :
    RunsTo verdict s (s.set 1 (if ∀ i, v i ≠ 0 then true :: (Codec.nat.vector n).put v
      else [false])) (verdictFee n) := by
  apply filled_spec hc h₇ h₂ v hv reg h₁₀
  by_cases yes : ∀ i, v i ≠ 0
  · rw [decide_eq_true yes,ite_eq_left rfl,ite_eq_left yes]
    have cp := copy_exec s (i := 30) (j := 1) (k := 6) (by decide) (by decide) (by decide) hc.spare
    rw [reg,h₁,List.append_nil] at cp
    have e := cp.seq (Executes.op _ (.push 1 true))
    simp only [Op.apply,Op.cost,State.set_here,State.set_set] at e
    exact e.within.mono (by have := vector_bound v hv; omega)
  · simp only [yes,decide_false,Bool.false_eq_true,↓reduceIte]
    have e := Executes.op s (.push 1 false)
    simp only [Op.apply,Op.cost,h₁] at e
    exact e.within.mono (by omega)

end GI.RAM.GraphControl
