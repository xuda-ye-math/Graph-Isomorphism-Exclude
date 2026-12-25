module

public import Isomorphism.First.Alternative.Promotion.Read
public import Isomorphism.First.Alternative.Register.Bounds

@[expose] public section

/-!
# Flattening the projected columns of a register

The list parser can also isolate the original cover generators
without disturbing the denominator and coset suffix.
-/

namespace GI.RAM.FrameTable.Promotion

open Window

variable {n : ℕ}
abbrev Column (n : ℕ) := List (Window.Table n × Window.Table n)

def project (xs : List (Column n)) := xs.flatMap fun row => row.map Prod.fst
def stream (xs : List (Column n)) := xs.flatMap wire

def scan := Program.loop (.nonempty 15) (.seq (batch first) (.op (.pop 15)))

theorem scan_run (xs : List (Column n)) (w : Bits) (s : State)
    (hi : s.reg 0 = stream xs ++ w) (hs : Clear s) (h₁₃ : s.reg 13 = [])
    (h₁₅ : s.reg 15 = ones xs.length) :
    RunsTo scan s ((((s.set 0 w).set 12
      ((source (project xs)).reverse ++ s.reg 12)).set 14
      (ones (project xs).length ++ s.reg 14)).set 15 [])
      (90*(n+1)^2*(project xs).length + 13*xs.length + 1) := by
  induction xs generalizing s with
  | nil =>
    change s.reg 0 = w at hi
    change s.reg 15 = [] at h₁₅
    simp only [show project ([] : List (Column n)) = [] from rfl,
      show source ([] : List (Window.Table n)) = [] from rfl,List.reverse_nil,List.length_nil,
      ones_zero,List.nil_append,State.set_eq _ hi, State.set_eq _ h₁₅, State.set_id,
      Nat.mul_zero,Nat.zero_add]
    exact (Executes.loop_stop (by simp [Test.eval,h₁₅])).within
  | cons a xs ih =>
    change s.reg 0 = (wire a ++ stream xs) ++ w at hi
    rw [List.append_assoc] at hi
    rw [List.length_cons,ones_succ] at h₁₅
    have hr := (batch_run read_first a _ s hi hs h₁₃).seq (Executes.op _ (.pop 15)).within
    simp (disch := decide) only [Op.cost,Op.apply,State.set_other,h₁₅,List.tail_cons] at hr
    have ht := ((((hs.move (i := 0) (by decide) (stream xs ++ w)).move (i := 12) (by decide)
      ((source (a.map Prod.fst)).reverse ++ s.reg 12)).move (i := 14) (by decide)
      (ones a.length ++ s.reg 14)).move (i := 15) (by decide) (ones xs.length))
    have he := RunsTo.loop_step (b := .nonempty 15) (by simp [Test.eval,h₁₅]) hr
      (ih _ (by simp) ht h₁₃ (by simp))
    simp (disch := decide) only [set_order,State.set_here,State.set_other,State.set_set] at he
    rw [← List.append_assoc (ones _),← ones_add,Nat.add_comm (project xs).length] at he
    rw [show project (a::xs) = a.map Prod.fst ++ project xs from rfl,source,
      List.flatMap_append,List.reverse_append,List.append_assoc,List.length_append,
      List.length_map,List.length_cons,Nat.mul_add,Nat.mul_succ]
    apply he.mono
    omega

theorem source_length (ps : List (Window.Table n)) : (source ps).length ≤ ps.length*(n+1)^2 := by
  have he := FrameTable.list_size ps
  change (Codec.nat.put ps.length ++ source ps).length ≤ _ at he
  rw [List.length_append,Codec.nat_length] at he
  omega

theorem finish_run (ps : List (Window.Table n)) (s : State) (h₁ : s.reg 1 = [])
    (h₁₂ : s.reg 12 = (source ps).reverse) (h₁₄ : s.reg 14 = ones ps.length) :
    RunsTo finish s (((s.set 1 ((Codec.permutation n).list.put ps)).set 12 []).set 14 [])
      (10*(n+1)^2*ps.length + 5) := by
  have ht := transfer_exec s (show 12 ≠ 1 by decide) _ h₁₂
  rw [h₁,List.append_nil,List.reverse_reverse,List.length_reverse] at ht
  have he := ht.seq (prependUnary_exec _ (show 14 ≠ 1 by decide) _ h₁₄)
  rw [State.set_here,State.swap_set _ (show 14 ≠ 1 by decide),
    State.set_set,State.swap_set _ (show 12 ≠ 1 by decide)] at he
  apply he.within.mono
  have hl := source_length ps
  ring_nf at hl ⊢
  omega

structure Open (s : State) : Prop extends Clear s where
  h₁ : s.reg 1 = []
  h₁₂ : s.reg 12 = []
  h₁₃ : s.reg 13 = []
  h₁₄ : s.reg 14 = []
  h₁₅ : s.reg 15 = []

theorem Open.low {s : State} (h : First.low s) : Open s :=
  ⟨⟨h 2 (by decide),h 4 (by decide),h 7 (by decide)⟩,h 1 (by decide),h 12 (by decide),
    h 13 (by decide),h 14 (by decide),h 15 (by decide)⟩

theorem Open.atZero {s : State} (h : Open s) (w : Bits) : Open (s.set 0 w) :=
  ⟨h.toClear.move (by decide) _,h.h₁,h.h₁₂,h.h₁₃,h.h₁₄,h.h₁₅⟩

theorem finish_from (ps : List (Window.Table n)) (s : State) (hs : Open s) :
    RunsTo finish ((s.set 12 (source ps).reverse).set 14 (ones ps.length))
      (s.set 1 ((Codec.permutation n).list.put ps)) (10*(n+1)^2*ps.length+5) := by
  have hr := finish_run ps ((s.set 12 (source ps).reverse).set 14 (ones ps.length))
    hs.h₁ rfl rfl
  rw [State.swap_set _ (show 1 ≠ 12 by decide),State.swap_set _ (show 14 ≠ 12 by decide),
    State.set_set,State.set_eq _ hs.h₁₂,State.swap_set _ (show 1 ≠ 14 by decide),
    State.set_set,State.set_eq _ hs.h₁₄] at hr
  exact hr

def flatten := Program.seq (readUnary 0 15) (.seq scan finish)

theorem flatten_run (m : ℕ) (l : Fin m → Column n) (s : State) (h : s.reg 0 = vector l)
    (hs : Open s) :
    RunsTo flatten s ((s.set 0 []).set 1
      ((Codec.permutation n).list.put (project (List.ofFn l))))
      (100*(n+1)^2*(project (List.ofFn l)).length + 17*m + 11) := by
  let xs := List.ofFn l
  change s.reg 0 = Codec.nat.put xs.length ++ stream xs at h
  have hr := readUnary_exec s (show 0 ≠ 15 by decide) _ _ h
  rw [hs.h₁₅,List.append_nil] at hr
  have ht := (hs.toClear.move (i := 0) (by decide) (stream xs)).move (i := 15)
    (by decide) (ones xs.length)
  have hc := scan_run xs [] _ (by simp) ht hs.h₁₃ (by simp)
  simp (disch := decide) only [set_order,State.set_set,State.set_other,hs.h₁₂,hs.h₁₄,
    List.append_nil] at hc
  rw [State.swap_set _ (show 14 ≠ 15 by decide),State.swap_set _ (show 12 ≠ 15 by decide),
    State.set_set,State.set_eq _ (show (s.set 0 []).reg 15 = [] from hs.h₁₅)] at hc
  have he := hr.within.seq (hc.seq (finish_from (project xs) _ (hs.atZero [])))
  simp only [xs,List.length_ofFn] at he
  apply he.mono
  ring_nf
  omega

def extract := Program.seq (batch table) finish

theorem extract_run (ps : List (Window.Table n)) (w : Bits) (s : State)
    (hi : s.reg 0 = (Codec.permutation n).list.put ps ++ w) (hs : Open s) :
    RunsTo extract s ((s.set 0 w).set 1 ((Codec.permutation n).list.put ps))
      (100*(n+1)^2*ps.length+16) := by
  have hr := batch_run read_table ps w s hi hs.toClear hs.h₁₃
  rw [List.map_id,hs.h₁₂,hs.h₁₄,List.append_nil,List.append_nil] at hr
  have he := hr.seq (finish_from ps _ (hs.atZero w))
  apply he.mono
  ring_nf
  omega

end GI.RAM.FrameTable.Promotion
