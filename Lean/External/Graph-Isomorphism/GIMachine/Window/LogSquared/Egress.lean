module

public import GIMachine.Window.LogSquared.Emit

@[expose] public section

/-!
# Serializing a canonical answer after its final cell

Both failure and success are lists. Cell two of the header records the
number of payload cells, so the end address needs no external parameter.
-/

namespace GI.Machine.ValueEntry

def putAll : Stmt := .loop (.reg 1) emitCell

variable {p : Program} {st : State} {N : ℕ}

theorem put_run (l : List ℕ)
    (h : Slice st.mem (st.regs 0) l) (hn : st.regs 1 = l.length)
    (ha : st.regs 0 + l.length ≤ st.regs 2) (hb : st.regs 2 + (bits l).length ≤ N) :
    ∃ u c, Runs p putAll st .normal u c ∧ emits st u (st.regs 2) (digits (bits l)) ∧
      u.regs 2 = st.regs 2 + (bits l).length ∧ u.regs 4 = st.regs 4 ∧
      c ≤ ((bits l).length+1)*(80*N+180) := by
  induction l generalizing st with
  | nil =>
    refine ⟨_,_,Runs.loop_exit (by simp [hn]),⟨by simp, by simp [Slice,digits]⟩,rfl,rfl,?_⟩
    simp [hn,len_zero]
  | cons x l ih =>
    rw [split] at h
    have hlen : (bits (x::l)).length = x+1+(bits l).length := by
      simp [Nat.add_assoc,Nat.add_comm]
    rw [hlen] at hb
    simp only [List.length_cons] at hn ha
    obtain ⟨v,c,hr,he,h2,h0,h1,h4,hc⟩ :=
      emit_run (p := p) h.1 rfl (by omega : st.regs 2+x ≤ N) (by omega) (by omega)
    have hrest : Slice v.mem (v.regs 0) l := by
      intro i hi
      rw [h0, he.1 _ (by omega)]
      exact h.2 i hi
    obtain ⟨u,t,hs,hw,hu,hv,ht⟩ :=
      ih hrest (by omega) (by omega) (by omega)
    refine ⟨u,_, Runs.loop_step (by simp [hn]) hr hs,?_,by omega,hv.trans h4,?_⟩
    · rw [show digits (bits (x::l)) =
        (List.replicate x 1 ++ [0]) ++ digits (bits l) by simp [digits]]
      apply he.join
      simpa [h2,Nat.add_assoc] using hw
    · rw [hlen, evalExpr_reg]
      have := len_le_self (st.regs 1)
      have hN : st.regs 1 ≤ N := by omega
      linarith [Nat.zero_le (x*N),Nat.zero_le x,Nat.zero_le N]

def startOutput : Stmt :=
  .assign 1 (.load (.reg 0 + 2) + 3) ;;
  .assign 4 (.reg 0 + .reg 1) ;; .assign 2 (.reg 4 + 1)

def egress : Stmt :=
  startOutput ;; putAll ;; .store (.reg 4) (.reg 2 - (.reg 4 + 1)) ;; .ret (.reg 4)

theorem start_run (w : List Cited.Val) (h : Cited.ValAt st.mem (st.regs 0) (.list w)) :
    let l := (Cited.Val.list w).cells
    ∃ u c, Runs p startOutput st .normal u c ∧ u.mem = st.mem ∧
      u.regs 0 = st.regs 0 ∧ u.regs 1 = l.length ∧ u.regs 4 = st.regs 0 + l.length ∧
      u.regs 2 = u.regs 4 + 1 ∧ c ≤ 30*(st.regs 0 + l.length + 5) := by
  have h2 := h 2 (by simp)
  simp at h2
  have h3 : len 3 = 2 := rfl
  have htwo : len 2 = 2 := rfl
  refine ⟨_,_, Runs.seq_normal (Runs.assign _ _) (Runs.seq_normal (Runs.assign _ _)
    (Runs.assign _ _)),rfl,?_⟩
  simp [h2,h3,htwo]
  have := len_le_self (st.regs 0)
  have := len_le_self (st.regs 0+2)
  have := len_le_self (Cited.Val.cellsList w).length
  have := len_le_self ((Cited.Val.cellsList w).length+3)
  have := len_le_self (st.regs 0+((Cited.Val.cellsList w).length+3))
  omega

theorem send_run (w : List Cited.Val) (h : Cited.ValAt st.mem (st.regs 0) (.list w)) :
    let l := (Cited.Val.list w).cells
    let N := st.regs 0 + l.length + 1 + (bits l).length
    ∃ u c B, Runs p egress st (.returned B) u c ∧
      Turing.rawOutput u.mem B = bits l ∧ u.mem B = (bits l).length ∧
      c ≤ 500*(N+1)^2 := by
  intro l N
  obtain ⟨v,t,hr,hm,h0,h1,h4,h2,ht⟩ := start_run (p := p) w h
  change v.regs 4 = st.regs 0 + l.length at h4
  have hN : v.regs 2 + (bits l).length = N := by rw [h2,h4]
  obtain ⟨u,c,hs,he,hu,hv,hc⟩ :=
    put_run (p := p) l (st := v) (by rw [hm,h0]; exact h) h1
      (by rw [h0,h2,h4]; omega) hN.le
  have hd : u.regs 2 - (u.regs 4 + 1) = (bits l).length := by rw [hu,h2,hv]; omega
  have hslice := he.2
  rw [h2,← hv] at hslice
  refine ⟨_,_,_,Runs.seq_normal hr (Runs.seq_normal hs
    (Runs.seq_normal (Runs.store _ _) (Runs.ret _))), ?_,?_,?_⟩
  · apply dump
    · simp only [evalExpr_reg,Expr.sub_eq,Expr.add_eq,evalExpr_bin,Expr.ofNat_eq,
        evalExpr_const,BinOp.eval_add,BinOp.eval_sub,hd]
      exact hslice.keep (Or.inl (by omega)) _
    · simp [hd]
  · simp [hd]
  · simp [hd]
    change t ≤ 30*(st.regs 0 + l.length + 5) at ht
    have := len_le_self (u.regs 2)
    have := len_le_self (u.regs 4)
    have := len_le_self (u.regs 4 + 1)
    have := len_le_self (bits l).length
    have hn : (bits l).length + 1 ≤ N + 1 := by omega
    have hcost := hc.trans (Nat.mul_le_mul_right _ hn)
    nlinarith [Nat.zero_le N]

end GI.Machine.ValueEntry
