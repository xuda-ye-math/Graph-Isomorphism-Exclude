module

public import Workspace.Lang.Lib.Basic
public import Workspace.Lang.CorrectMain
public import Workspace.Machine.Compose

@[expose] public section

/-!
# Entry point for a compiled function in the inherited-decomposition language

The first cell contains the address directly following the input value.
The wrapper passes it to the compiler as the heap pointer and reads it
again after the call to return the output address.
-/

namespace GI.Machine.ValueEntry

open Cited

def body (f : ℕ) : Stmt :=
  .seq (.call 0 (1+f+1) [.load (.const 0), .const 0, .const 1]) (.ret (.load (.const 0)))

def program (P : Lang.Program) (f : ℕ) : Program :=
  ⟨body f :: (Lang.compile P).shifted 1⟩

theorem embedded (P : Lang.Program) (f : ℕ) :
    Embeds (program P f) (Lang.compile P) 1 :=
  Embeds.of_append (A := [body f]) (B := []) (by simp [program])

def Layout (m : ℕ → ℕ) (v : Val) : Prop :=
  m 0 = v.size + 1 ∧ ValAt m 1 v

theorem invoke {P : Lang.Program} {f : ℕ} {v : Val} {Q : Val → ℕ → Prop}
    (h : Lang.FunAll P f v Q) {m : ℕ → ℕ} (hl : Layout m v) :
    ∃ fuel mem r c, run (program P f) m fuel = some (mem,r,c) ∧
      ∃ w t, Q w t ∧ r = v.size+1 ∧ ValAt mem r w ∧
        (∀ a < r, mem a = m a) ∧ w.wt + 1 ≤ t ∧
        c ≤ 403 * (t + len r + 2)^(P.degree + 2) + 2 * len r + 20 := by
  obtain ⟨e, he, heval⟩ := h
  let st : State := ⟨m, fun _ => 0⟩
  let args : List Expr := [.load (.const 0), .const 0, .const 1]
  let start : State := ⟨m,fun i => (evalArgs st args).1.getD i 0⟩
  have hzero : start.regs 0 = m 0 := rfl
  have htwo : start.regs 2 = 1 := rfl
  have hval : ValAt start.mem (start.regs 2) v := by rw [htwo]; exact hl.2
  have hle : start.regs 2 + v.size ≤ m 0 := by rw [htwo, hl.1]; omega
  obtain ⟨o,out,c,hr,w,t,hq,ho,hw,hm,ht,hc⟩ :=
    Lang.wp_funBody_main P.consts heval hzero hval hle
  have hemb := embedded P f
  have call := Runs.call (r := 0) (args := args) (st := st)
    (hemb _ _ (Lang.compile_fun he)) (hr.shift hemb)
  have hseq := Runs.seq_normal call (Runs.ret (.load (.const 0)))
  have hmem : out.mem 0 = m 0 := hm 0 (by rw [hl.1]; omega)
  refine exists_run_of_wp (p := program P f) (body := body f) (mem := m)
    (Q := fun mem r c => ∃ w t, Q w t ∧ r = v.size+1 ∧ ValAt mem r w ∧
      (∀ a < r, mem a = m a) ∧ w.wt + 1 ≤ t ∧
      c ≤ 403 * (t + len r + 2)^(P.degree + 2) + 2 * len r + 20) rfl ?_
  refine WP.intro hseq ?_
  simp only [Outcome.retVal, evalExpr, hmem, args, evalArgs, st, len_zero, len_one]
  exact ⟨w,t,hq,hl.1,hw,hm,ht,by omega⟩

end GI.Machine.ValueEntry
