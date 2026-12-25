module

public import GIMachine.Graph.Controller.Measure
public import GIMachine.Graph.Controller.Expand

@[expose] public section

/-!
# Scanning all layers for the peak of one vertex

The loop records the width of the mask before each expansion. It
runs once for every radius from zero through n inclusive. Hence
the saturated layer is tested even for the smallest components.
-/

namespace GI.RAM.GraphControl

open Gate GI.Graph.Search

variable {n table len : ℕ} {s : State} {r : Rows n}

def peakStep (table : ℕ) : Program :=
  .seq (recordSize table) (.seq (expand table) (.op (.pop 19)))
def peakLoop (table : ℕ) : Program := .loop (.nonempty 19) (peakStep table)
def peakStart : Program := .seq (copy 7 19 6) (.op (.push 19 true))
def runPeak (table : ℕ) : Program :=
  .seq writeSeed (.seq peakStart (.seq (peakLoop table) (clear 17)))

def peakStepFee (n len : ℕ) := 1 + recordFee n len + (1 + expandFee n len + 1)
def peakLoopFee (n len k : ℕ) := k * (1 + peakStepFee n len) + 1
def peakFee (n len : ℕ) :=
  1 + initFee n + (1 + (13*n+5) + (1 + peakLoopFee n len (n+1) + (2*n+1)))

def stage (s : State) (r : Rows n) (a : Fin n) (i k : ℕ) : State :=
  ((s.set 19 (ones k)).set 23 (ones (high r a i))).set 17 (List.ofFn (marks r a i))

theorem peakStep_run (h : RowsAt s table r len) (a : Fin n) (i k : ℕ)
    (h₃ : s.reg 3 = []) (h₁₈ : s.reg 18 = []) (h₂₂ : s.reg 22 = []) :
    RunsTo (peakStep table) (stage s r a i (k+1)) (stage s r a (i+1) k) (peakStepFee n len) := by
  let v := stage s r a i (k+1)
  have hv : RowsAt v table r len :=
    ((h.set (i := 19) (by omega) _).set (i := 23) (by omega) _).set (i := 17) (by omega) _
  have first := recordSize_run hv (m := marks r a i) rfl (by simp [v,stage,h₃])
    (by simp [v,stage,h₂₂]) (high r a i) rfl
  let u := v.set 23 (ones (high r a (i+1)))
  have hu : RowsAt u table r len := hv.set (i := 23) (by omega) _
  have next := expand_run hu (marks r a i) rfl (by simp [u,v,stage,h₃])
    (by simp [u,v,stage,h₁₈])
  let t := u.set 17 (List.ofFn (marks r a (i+1)))
  have pop : Executes (.op (.pop 19)) t (stage s r a (i+1) k) 1 := by
    simpa [Op.apply, Op.cost, t,u,v,stage,ones_succ,
      State.swap_set _ (by decide : 17 ≠ 23), State.swap_set _ (by decide : 17 ≠ 19),
      State.swap_set _ (by decide : 23 ≠ 19)] using Executes.op t (.pop 19)
  exact first.seq (next.seq pop.within)

theorem peakLoop_run (h : RowsAt s table r len) (a : Fin n) (i k : ℕ)
    (h₃ : s.reg 3 = []) (h₁₈ : s.reg 18 = []) (h₂₂ : s.reg 22 = []) :
    RunsTo (peakLoop table) (stage s r a i k) (stage s r a (i+k) 0)
      (peakLoopFee n len k) := by
  induction k generalizing i with
  | zero =>
    rw [Nat.add_zero]
    exact (Executes.loop_stop (s := stage s r a i 0) (b := .nonempty 19)
      (p := peakStep table) (by simp [Test.eval,stage])).within.mono (by simp [peakLoopFee])
  | succ k ih =>
    have loop := RunsTo.loop_step (b := .nonempty 19) (by simp [Test.eval,stage,ones_succ])
      (peakStep_run h a i k h₃ h₁₈ h₂₂) (ih (i+1))
    rw [show i+1+k = i+(k+1) by omega] at loop
    exact loop.mono (by unfold peakLoopFee; rw [Nat.succ_mul]; omega)

theorem peakStart_exec (h : RowsAt s table r len) (hc : s.reg 19 = []) :
    Executes peakStart s (s.set 19 (ones (n+1))) (13*n+5) := by
  have cp := copy_exec s (i := 7) (j := 19) (k := 6)
    (by decide) (by decide) (by decide) h.spare
  rw [h.order, hc, List.append_nil, ones_length] at cp
  have h := cp.seq (Executes.op _ (.push 19 true))
  simp only [Op.apply, Op.cost, State.set_here, State.set_set, ← ones_succ] at h
  rw [show 13*n+5 = 1+(13*n+3)+1 by omega]
  exact h

theorem runPeak_spec (h : RowsAt s table r len) (a : Fin n) (ha : s.reg 9 = ones (a.val+1))
    (h₃ : s.reg 3 = []) (h₁₇ : s.reg 17 = []) (h₁₈ : s.reg 18 = []) (h₁₉ : s.reg 19 = [])
    (h₂₂ : s.reg 22 = []) (h₂₃ : s.reg 23 = []) :
    RunsTo (runPeak table) s (s.set 23 (ones (high r a (n+1)))) (peakFee n len) := by
  have seedRun := writeSeed_run h a ha h₃ h₁₇
  have counter := peakStart_exec (h.set (i := 17) (by omega) (List.ofFn (seed a))) (by simp [h₁₉])
  have beginEq : (s.set 17 (List.ofFn (seed a))).set 19 (ones (n+1)) =
      stage s r a 0 (n+1) := by
    simp only [stage,high,marks,ones_zero,State.swap_set _ (by decide : 17 ≠ 19),
      State.swap_set _ (by decide : 19 ≠ 23),s.set_eq h₂₃]
  rw [beginEq] at counter
  have loop := peakLoop_run h a 0 (n+1) h₃ h₁₈ h₂₂
  rw [Nat.zero_add] at loop
  have clean := clear_exec (stage s r a (n+1) 0) 17 _ (State.set_here ..)
  have finish : (stage s r a (n+1) 0).set 17 [] = s.set 23 (ones (high r a (n+1))) := by
    simp only [stage,State.set_set,ones_zero,s.set_eq h₁₉,
      State.swap_set _ (by decide : 23 ≠ 17), s.set_eq h₁₇]
  rw [finish,List.length_ofFn] at clean
  exact seedRun.seq (counter.within.seq (loop.seq clean.within))

end GI.RAM.GraphControl
