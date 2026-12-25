module

public import GIMachine.Window.Project
public import GIMachine.Window.Generators

@[expose] public section

/-!
# Projecting successive tables with their order preserved

A loop consumes the generator rows and the representative. The
temporary stack holds the reverse of the entire output, including
its previous rows. A single transfer restores all records in order.
-/

namespace GI.RAM.Window.Projection

variable {n : ℕ}

def step := Program.seq project (.seq (transfer 1 8) (.op (.pop 10)))

def stepPrice (n len : ℕ) := price n len + 5*(n+1)^2 + 5

theorem step_run (p : Table n) (s : State) (w v : Bits)
    (h : s.reg 0 = (Codec.permutation (n*n)).put (square n p) ++ w)
    (hc : s.reg 10 = true :: v) (hd : s.reg 7 = ones n)
    (he : clean s) (ho : s.reg 1 = []) :
    RunsTo step s (((s.set 0 w).set 8
      (((Codec.permutation n).put p).reverse ++ s.reg 8)).set 10 v)
      (stepPrice n (s.reg 0).length) := by
  have hp := project_run p s w h hd he
  rw [ho,List.append_nil] at hp
  have hr := hp.seq ((transfer_exec _ (show 1 ≠ 8 by decide) _
    (State.set_here ..)).seq (Executes.op _ (.pop 10))).within
  simp (disch := decide) only [Op.cost,Op.apply,State.set_set,State.set_other,hc,
    List.tail_cons] at hr
  rw [State.set_eq _ (show (s.set 0 w).reg 1 = [] from ho)] at hr
  have hl := table_length p
  exact hr.mono (by unfold stepPrice; omega)

theorem step_mono {a b : ℕ} (h : a ≤ b) : stepPrice n a ≤ stepPrice n b :=
  Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _) _) _

def scanTables := Program.loop (.nonempty 10) step

theorem scan_run (ps : List (Table n)) (s : State) (w : Bits) (B : ℕ)
    (h : s.reg 0 = records (ps.map (square n)) ++ w) (hb : (s.reg 0).length ≤ B)
    (hc : s.reg 10 = ones ps.length) (hd : s.reg 7 = ones n)
    (he : clean s) (ho : s.reg 1 = []) :
    RunsTo scanTables s (((s.set 0 w).set 8 ((records ps).reverse ++ s.reg 8)).set 10 [])
      ((stepPrice n B + 1)*ps.length + 1) := by
  induction ps generalizing s with
  | nil =>
    change s.reg 0 = w at h
    change s.reg 10 = [] at hc
    rw [State.set_eq _ h,show records ([] : List (Table n)) = [] from rfl,
      List.reverse_nil,List.nil_append,State.set_id,State.set_eq _ hc,List.length_nil,
      Nat.mul_zero,Nat.zero_add]
    exact (Executes.loop_stop (by simp [Test.eval,hc])).within
  | cons p ps ih =>
    rw [List.map_cons,records,List.flatMap_cons,List.append_assoc] at h
    rw [List.length_cons,ones_succ] at hc
    have hl : (records (ps.map (square n)) ++ w).length ≤ B := by
      rw [h,List.length_append] at hb
      exact (Nat.le_add_left _ _).trans hb
    have hr := RunsTo.loop_step (b := .nonempty 10) (by simp [Test.eval,hc])
      ((step_run p s _ _ h hc hd he ho).mono (step_mono hb))
      (ih _ (by simp [records]) hl (State.set_here ..) hd he ho)
    simp (disch := decide) only [set_order,State.set_set,State.set_here,State.set_other] at hr
    rw [records,List.flatMap_cons,List.reverse_append,List.append_assoc,
      List.length_cons,Nat.mul_succ]
    exact hr.mono (by omega)

end GI.RAM.Window.Projection
