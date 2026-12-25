module

public import GIMachine.Window.LogSquared.Read

@[expose] public section

/-!
# Loading the complete argument, including its heap boundary
-/

namespace GI.Machine.ValueEntry

def scan : Stmt := .loop (.lt (.reg 0) (.load 0 + 1)) takeCell

variable {p : Program} {st : State} {a N : ℕ}

theorem scan_run (l pre : List ℕ)
    (ha : st.regs 0 = a) (hb : st.regs 1 = 1 + pre.length)
    (hN : st.mem 0 = N) (hle : 1 + pre.length ≤ a)
    (hend : a + (bits l).length = N + 1)
    (hpre : Slice st.mem 1 pre) (h : Slice st.mem a (digits (bits l))) :
    ∃ u c, Runs p scan st .normal u c ∧ Slice u.mem 1 (pre ++ l) ∧
      u.regs 1 = 1 + (pre ++ l).length ∧ c ≤ ((bits l).length+1)*(80*N+160) := by
  induction l generalizing st a pre with
  | nil =>
    simp only [bits_nil,List.length_nil,Nat.add_zero] at hend
    refine ⟨_,_,Runs.loop_exit (by simp [ha,hN,hend]),by simpa,by simpa,?_⟩
    simp [ha,hN,hend,len_zero]
    have := len_le_self N
    have := len_le_self (N+1)
    omega
  | cons x l ih =>
    have hlen : (bits (x::l)).length = x+1+(bits l).length := by
      simp [Nat.add_assoc,Nat.add_comm]
    rw [hlen] at hend
    have hd : digits (bits (x::l)) =
        (List.replicate x 1 ++ [0]) ++ digits (bits l) := by simp [digits]
    rw [hd, append] at h
    simp only [List.length_append, List.length_replicate, List.length_cons,
      List.length_nil] at h
    obtain ⟨v,t,hr,hm,h0,h1,hc⟩ :=
      take_run (p := p) ha hb h.1 (by omega : a+x ≤ N) hle
    have hv : v.mem 0 = N := by rw [hm, Function.update_of_ne (by omega : 0 ≠ 1 + pre.length),hN]
    have htail : Slice v.mem (a+x+1) (digits (bits l)) := by
      rw [hm, Nat.add_assoc]
      exact h.2.keep (Or.inl (by omega)) _
    obtain ⟨u,c,hs,hslice,hreg,hcost⟩ :=
      ih (pre ++ [x]) h0 (by simp [h1]; omega) hv (by simp; omega) (by omega)
        (by rw [hm]; exact hpre.push x) htail
    have htest : (evalExpr st (.lt (.reg 0) (.load 0 + 1))).1 ≠ 0 := by
      simp [ha,hN]; omega
    rw [List.append_assoc, List.singleton_append] at hslice hreg
    refine ⟨u,_,Runs.loop_step htest hr hs,hslice,hreg,?_⟩
    rw [hlen]
    simp only [Expr.lt,evalExpr_bin,evalExpr_reg,evalExpr_load,Expr.add_eq,Expr.ofNat_eq,
      evalExpr_const,BinOp.eval_add,ha,hN,len_zero,len_one]
    have := len_le_self a
    have := len_le_self N
    have := len_le_self (N+1)
    linarith [Nat.zero_le (x*N),Nat.zero_le x,Nat.zero_le N]

def ingest : Stmt :=
  .assign 0 1 ;; .assign 1 1 ;; scan ;; .store 0 (.reg 1)

theorem ingest_run (v : Cited.Val) (h : st.mem = Turing.rawInput (bits v.cells)) :
    ∃ u c, Runs p ingest st .normal u c ∧ Layout u.mem v ∧
      c ≤ 200*((bits v.cells).length+1)^2 := by
  obtain ⟨u,t,hr,hm,h1,hc⟩ := scan_run (p := p) (st := ⟨st.mem,
    Function.update (Function.update st.regs 0 1) 1 1⟩) (N := (bits v.cells).length)
    (a := 1) v.cells [] (by simp) (by simp) (by simp [h,Turing.rawInput])
    (by simp) (by omega) (by simp [Slice]) (by rw [h]; exact load _)
  simp only [List.nil_append] at hm h1
  have hh : u.regs 1 = v.size+1 := h1.trans (Nat.add_comm _ _)
  refine ⟨_,_,Runs.seq_normal (Runs.assign _ _) (Runs.seq_normal (Runs.assign _ _)
    (Runs.seq_normal hr (Runs.store _ _))), ?_,?_⟩
  · simp only [evalExpr_reg, Expr.ofNat_eq, evalExpr_const, hh]
    exact ⟨Function.update_self ..,hm.keep (Or.inl (by decide)) _⟩
  · simp [hh,len_zero]
    have := len_le_self (v.size+1)
    have hlen : v.size ≤ (bits v.cells).length := by
      change v.cells.length ≤ _
      generalize v.cells = l
      induction l with
      | nil => simp
      | cons x l ih => simp; omega
    nlinarith

end GI.Machine.ValueEntry
