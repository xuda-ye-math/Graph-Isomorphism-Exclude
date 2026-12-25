module

public import Isomorphism.First.Alternative.Register.Record

@[expose] public section

/-!
# Processing a list of roots or relations

The number of records is retained in register 14. Register 12 keeps
the reverse of the paired output. Both accumulators can therefore be
shared across the two successive lists.
-/

namespace GI.RAM.FrameTable

open Window

variable {n m N : ℕ} {o : Fin n → Fin m} {a : Fin m} {s : State}
    {r : Bool} {ps : List (Table n)} {gs : List (Table n × Table n)}

def source (ps : List (Table n)) := ps.flatMap (Codec.permutation n).put
def output (gs : List (Table n × Table n)) := gs.flatMap paired

def loop (r : Bool) := Program.loop (.nonempty 13) (.seq (.op (.pop 13)) (append r))

theorem loop_run (h : Room o a N s) (hg : List.Forall₂ (Record o a r) ps gs) (w : Bits)
    (hp : s.reg 0 = source ps ++ w) (hw : (s.reg 0).length ≤ N) (hc : s.reg 13 = ones ps.length) :
    RunsTo (loop r) s (((s.set 0 w).set 12 ((output gs).reverse ++ s.reg 12)).set 13 [])
      ((450*N^2+3)*ps.length + 1) := by
  induction hg generalizing s with
  | nil =>
    rw [show source ([] : List (Table n)) = [] by rfl, List.nil_append] at hp
    change s.reg 13 = [] at hc
    rw [State.set_eq _ hp, show output ([] : List (Table n × Table n)) = [] by rfl,
      List.reverse_nil,List.nil_append,State.set_id,State.set_eq _ hc,List.length_nil,Nat.mul_zero]
    exact (Executes.loop_stop (by simp [Test.eval,hc])).within
  | @cons p g ps gs head _ ih =>
    rw [source,List.flatMap_cons,List.append_assoc] at hp
    rw [List.length_cons,ones_succ] at hc
    have hr := Executes.op s (.pop 13)
    simp only [Op.apply,Op.cost,hc,List.tail_cons] at hr
    have ha := append_run (h.move (i := 13) (by decide) (ones ps.length)) head _ hp hw
    have he := hr.within.seq ha
    have hw' : (source ps ++ w).length ≤ N := by
      rw [hp,List.length_append] at hw
      exact (Nat.le_add_left _ _).trans hw
    have hc' := (((h.move (i := 13) (by decide) (ones ps.length)).move
      (i := 0) (by decide) (source ps ++ w)).move (i := 12) (by decide)
      ((paired g).reverse ++ s.reg 12))
    have hi := ih hc' (by simp) (by simpa using hw') (by simp)
    have hl := RunsTo.loop_step (b := .nonempty 13) (by simp [Test.eval,hc]) he hi
    simp (disch := decide) only [set_order, State.set_set, State.set_here] at hl
    rw [State.swap_set _ (show 13 ≠ 12 by decide), State.set_set] at hl
    rw [output,List.flatMap_cons,List.reverse_append,List.append_assoc,List.length_cons,Nat.mul_succ]
    apply hl.mono
    omega

def batch (r : Bool) := Program.seq (readUnary 0 13) (.seq (copy 13 14 4) (loop r))

theorem batch_run (h : Room o a N s) (hg : List.Forall₂ (Record o a r) ps gs) (w : Bits)
    (hp : s.reg 0 = (Codec.permutation n).list.put ps ++ w) (hw : (s.reg 0).length ≤ N)
    (hc : s.reg 13 = []) :
    RunsTo (batch r) s (((s.set 0 w).set 12 ((output gs).reverse ++ s.reg 12)).set 14
      (ones ps.length ++ s.reg 14)) (470*N^2*ps.length + 9) := by
  change s.reg 0 = (Codec.nat.put ps.length ++ source ps) ++ w at hp
  rw [List.append_assoc] at hp
  have hr := readUnary_exec s (show 0 ≠ 13 by decide) _ _ hp
  rw [hc,List.append_nil] at hr
  let t := (s.set 0 (source ps ++ w)).set 13 (ones ps.length)
  have ht : Room o a N t := (h.move (i := 0) (by decide) _).move (i := 13) (by decide) _
  have cp := copy_exec t (show 13 ≠ 14 by decide) (show 13 ≠ 4 by decide) (by decide) ht.h₄
  simp only [t,State.set_here,ones_length] at cp
  have hm : (source ps ++ w).length ≤ N := by
    rw [hp,List.length_append] at hw
    exact (Nat.le_add_left _ _).trans hw
  have he := loop_run (ht.move (i := 14) (by decide) (ones ps.length ++ s.reg 14))
    hg w (by simp [t]) (by simpa [t] using hm) (by simp [t])
  have hl := hr.within.seq (cp.within.seq he)
  simp (disch := decide) only [t, set_order, State.set_set, State.set_other] at hl
  have hrm : ((s.set 0 w).set 12 ((output gs).reverse ++ s.reg 12)).reg 13 = [] := hc
  rw [State.swap_set _ (show 13 ≠ 12 by decide), State.set_set, State.set_eq _ hrm] at hl
  have hu : 1 ≤ N^2 := Nat.one_le_pow _ _ (by have := h.domain; omega)
  have hh := Nat.mul_le_mul_right ps.length (by omega : 450*N^2+3+17 ≤ 470*N^2)
  exact hl.mono (by rw [Nat.add_mul] at hh; omega)

end GI.RAM.FrameTable
