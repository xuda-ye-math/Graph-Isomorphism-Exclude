module

public import GIMachine.Window.LogSquared.Cells

@[expose] public section

/-!
# In-place conversion of unary bits to log-cost memory

Register 0 scans the next cell. Register 1 points to the next free
destination. Since each number has a delimiter the write cursor never
overtakes unread input.
-/

namespace GI.Machine.ValueEntry

open Function

def skipOnes : Stmt := .loop (.load (.reg 0)) (.assign 0 (.reg 0 + 1))

variable {p : Program} {st : State} {a N : ℕ}

theorem skip_run (x : ℕ) (h : Slice st.mem a (List.replicate x 1 ++ [0]))
    (ha : st.regs 0 = a) (hle : a+x ≤ N) :
    ∃ u t, Runs p skipOnes st .normal u t ∧ u.mem = st.mem ∧
      u.regs 0 = a+x ∧ u.regs 1 = st.regs 1 ∧ u.regs 2 = st.regs 2 ∧
      t ≤ (x+1)*(10*N+30) := by
  induction x generalizing a st with
  | zero =>
    have hz := (split.mp h).1
    refine ⟨_,_, Runs.loop_exit (by simp [ha,hz]), rfl,ha,rfl,rfl,?_⟩
    simp [ha,hz,len_zero]
    have := len_le_self a
    omega
  | succ x ih =>
    rw [List.replicate_succ, List.cons_append, split] at h
    let u : State := ⟨st.mem, update st.regs 0 (a+1)⟩
    have inc : Runs p (.assign 0 (.reg 0 + 1)) st .normal u
        ((evalExpr st (.reg 0 + 1)).2+1) := by
      simpa [u,ha] using (Runs.assign (p := p) (st := st) 0 (.reg 0 + 1))
    obtain ⟨v,t,hr,hm,hv,h1,h2,hc⟩ := ih (st := u) h.2 (by simp [u]) (by omega)
    refine ⟨v,_, Runs.loop_step (by simp [ha,h.1]) inc hr,hm,hv.trans (by omega),
      h1.trans (by simp [u]), h2.trans (by simp [u]),?_⟩
    simp only [ha,h.1,evalExpr_reg,evalExpr_load,len_one, Expr.add_eq,
      evalExpr_bin, Expr.ofNat_eq,evalExpr_const]
    rw [Nat.add_mul (x+1) 1]
    have := len_le_self a
    omega

def takeCell : Stmt :=
  .assign 2 (.reg 0) ;; skipOnes ;;
  .store (.reg 1) (.reg 0 - .reg 2) ;;
  .assign 0 (.reg 0 + 1) ;; .assign 1 (.reg 1 + 1)

theorem take_run {b x : ℕ} (ha : st.regs 0 = a) (hb : st.regs 1 = b)
    (h : Slice st.mem a (List.replicate x 1 ++ [0])) (hle : a+x ≤ N) (hba : b ≤ a) :
    ∃ u c, Runs p takeCell st .normal u c ∧
      u.mem = update st.mem b x ∧ u.regs 0 = a+x+1 ∧ u.regs 1 = b+1 ∧
      c ≤ (x+1)*(10*N+30) + (20*N+60) := by
  let t : State := ⟨st.mem,update st.regs 2 a⟩
  have set : Runs p (.assign 2 (.reg 0)) st .normal t (1 + len a + 1) := by
    simpa [ha,t] using (Runs.assign (p := p) (st := st) 2 (.reg 0))
  obtain ⟨u,c,hr,hm,h0,h1,h2,hc⟩ :=
    skip_run (p := p) (st := t) x h (by simp [t,ha]) hle
  have hu1 : u.regs 1 = b := h1.trans (by simp [t,hb])
  have hu2 : u.regs 2 = a := h2.trans (by simp [t])
  refine ⟨_,_,Runs.seq_normal set (Runs.seq_normal hr
    (Runs.seq_normal (Runs.store _ _) (Runs.seq_normal (Runs.assign _ _) (Runs.assign _ _)))), ?_⟩
  simp [hm,t,h0,hu1,hu2]
  have := len_le_self a
  have := len_le_self b
  have := len_le_self (a+x)
  have := len_le_self x
  omega

end GI.Machine.ValueEntry
