module

public import GIMachine.Window.LogSquared.Cells

@[expose] public section

/-!
# Writing one cell without disturbing unread entries
-/

namespace GI.Machine.ValueEntry

def emits (st u : State) (b : ℕ) (l : List ℕ) : Prop :=
  (∀ i < b, u.mem i = st.mem i) ∧ Slice u.mem b l

theorem emits.join {st u v : State} {b : ℕ} {l r : List ℕ} (h : emits st u b l)
    (k : emits u v (b+l.length) r) : emits st v b (l++r) := by
  refine ⟨fun i hi => (k.1 i (by omega)).trans (h.1 i hi),append.mpr ⟨?_,k.2⟩⟩
  intro i hi
  rw [k.1 (b+i) (by omega)]
  exact h.2 i hi

def ones : Stmt :=
  .loop (.reg 3) (.store (.reg 2) 1 ;; .assign 2 (.reg 2 + 1) ;; .assign 3 (.reg 3 - 1))

variable {st : State} {p : Program} {b x N : ℕ}

theorem ones_run (hx : st.regs 3 = x) (hb : st.regs 2 = b) (hle : b+x ≤ N) :
    ∃ u c, Runs p ones st .normal u c ∧ emits st u b (List.replicate x 1) ∧
      u.regs 2 = b+x ∧ u.regs 0 = st.regs 0 ∧ u.regs 1 = st.regs 1 ∧
      u.regs 4 = st.regs 4 ∧ c ≤ (x+1)*(20*N+60) := by
  induction x generalizing st b with
  | zero =>
    refine ⟨_,_,Runs.loop_exit (by simp [hx]),⟨by simp, by simp [Slice]⟩,hb,rfl,rfl,rfl,?_⟩
    simp [hx,len_zero]
  | succ x ih =>
    let u : State := ⟨Function.update st.mem b 1,Function.update
      (Function.update st.regs 2 (b+1)) 3 x⟩
    have step : ∃ c, Runs p (.store (.reg 2) 1 ;; .assign 2 (.reg 2 + 1) ;;
        .assign 3 (.reg 3 - 1)) st .normal u c ∧ c ≤ 15*N+50 := by
      have hr := Runs.seq_normal (Runs.store (p := p) (st := st) (.reg 2) 1)
        (Runs.seq_normal (Runs.assign 2 (.reg 2 + 1)) (Runs.assign 3 (.reg 3 - 1)))
      simp [hb,hx] at hr
      refine ⟨_,hr,?_⟩
      have := len_le_self b
      have := len_le_self (x+1)
      omega
    obtain ⟨c,hr,hc⟩ := step
    obtain ⟨v,t,hv,he,h2,h0,h1,h4,ht⟩ :=
      ih (st := u) (b := b+1) (by simp [u]) (by simp [u]) (by omega)
    have hfirst : emits st u b [1] := by
      refine ⟨fun i hi => ?_,split.mpr ⟨by simp [u],by simp [Slice]⟩⟩
      simp [u,Function.update_of_ne hi.ne]
    refine ⟨v,_,Runs.loop_step (by simp [hx]) hr hv,?_,h2.trans (by omega),
      h0.trans (by simp [u]), h1.trans (by simp [u]),h4.trans (by simp [u]),?_⟩
    · rw [List.replicate_succ]
      exact hfirst.join he
    · simp only [evalExpr_reg,hx]
      rw [Nat.add_mul (x+1) 1]
      have := len_le_self (x+1)
      omega

def emitCell : Stmt :=
  .assign 3 (.load (.reg 0)) ;; ones ;; .store (.reg 2) 0 ;;
  .assign 2 (.reg 2 + 1) ;; .assign 0 (.reg 0 + 1) ;; .assign 1 (.reg 1 - 1)

theorem emit_run (hx : st.mem (st.regs 0) = x) (hb : st.regs 2 = b) (hle : b+x ≤ N)
    (ha : st.regs 0 ≤ N) (hn : st.regs 1 ≤ N) :
    ∃ u c, Runs p emitCell st .normal u c ∧ emits st u b (List.replicate x 1 ++ [0]) ∧
      u.regs 2 = b+x+1 ∧ u.regs 0 = st.regs 0+1 ∧ u.regs 1 = st.regs 1-1 ∧
      u.regs 4 = st.regs 4 ∧ c ≤ (x+1)*(20*N+60) + (30*N+100) := by
  let v : State := ⟨st.mem, Function.update st.regs 3 x⟩
  have load : Runs p (.assign 3 (.load (.reg 0))) st .normal v
      ((evalExpr st (.load (.reg 0))).2+1) := by
    simpa [v,hx] using (Runs.assign (p := p) (st := st) 3 (.load (.reg 0)))
  obtain ⟨u,t,hr,he,h2,h0,h1,h4,ht⟩ :=
    ones_run (p := p) (st := v) (by simp [v]) (by simp [v,hb]) hle
  simp [v] at h0 h1 h4
  refine ⟨_,_,Runs.seq_normal load (Runs.seq_normal hr (Runs.seq_normal (Runs.store _ _)
    (Runs.seq_normal (Runs.assign _ _) (Runs.seq_normal (Runs.assign _ _) (Runs.assign _ _))))),
    ?_,?_⟩
  · apply he.join
    simp only [List.length_replicate,evalExpr_reg,h2,Expr.ofNat_eq,evalExpr_const]
    refine ⟨fun i hi => Function.update_of_ne hi.ne ..,split.mpr ⟨?_,by simp [Slice]⟩⟩
    simp
  · simp [h2,h0,h1,h4,hx,len_zero]
    have := len_le_self (b+x)
    have := len_le_self (st.regs 0)
    have := len_le_self (st.regs 1)
    have := len_le_self x
    omega

end GI.Machine.ValueEntry
