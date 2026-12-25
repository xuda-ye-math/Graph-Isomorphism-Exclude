module

public import GIMachine.WindowInput.Pair.Shift

@[expose] public section

/-!
# The two generator lists share one reversed output stream

Reading the left side and then the right side concatenates their
generators while saving the two shifts in distinct scratch registers.
-/

namespace GI.RAM.WindowInput.Pair

open Window

variable {n : ℕ}

def side (left : Bool) (i : ℕ) := Program.seq (readList left) (keepShift i)

def sideBits (ps : List (Table n)) (p : Table n) :=
  (Codec.permutation n).list.put ps ++ (Codec.permutation n).put p

theorem side_run (left : Bool) (i : ℕ) (hi : 18 < i)
    (ps : List (Table n)) (p : Table n) (s : State) (w : Bits)
    (h : s.reg 0 = sideBits ps p ++ w) (hd : s.reg 25 = ones n)
    (he : emptyTable s) (h₁ : s.reg 1 = []) (h₁₅ : s.reg 15 = []) (hx : s.reg i = []) :
    RunsTo (side left i) s ((((s.set 0 w).set 16
      ((records (ps.map (active left))).reverse ++ s.reg 16)).set 18
      (ones ps.length ++ s.reg 18)).set i ((Codec.permutation n).put p⁻¹))
      (300*(n+1)^4*(ps.length+1)) := by
  rw [sideBits,List.append_assoc] at h
  have hr := (readList_run left ps s _ h hd he h₁ h₁₅).seq (keepShift_run i
    (by omega) p _ w (by simp) he (by simp [h₁])
    (by simp [show i ≠ 18 by omega,show i ≠ 16 by omega,show i ≠ 0 by omega,hx]))
  rw [State.swap_set _ (show 18 ≠ 0 by decide),State.swap_set _ (show 16 ≠ 0 by decide),
    State.set_set] at hr
  refine hr.mono ?_
  ring_nf
  omega

def generators (ps qs : List (Table n)) :=
  ps.map (active true) ++ qs.map (active false)

theorem generators_length (ps qs : List (Table n)) :
    (generators ps qs).length = ps.length + qs.length := by simp [generators]

theorem generators_records (ps qs : List (Table n)) :
    records (generators ps qs) =
      records (ps.map (active true)) ++ records (qs.map (active false)) :=
  List.flatMap_append

def sides := Program.seq (side true 19) (side false 20)

def pending (ps : List (Table n)) (p : Table n) (qs : List (Table n)) (q : Table n)
    (s : State) :=
  (((s.set 16 (records (generators ps qs)).reverse).set 18
    (ones (generators ps qs).length)).set 19 ((Codec.permutation n).put p⁻¹)).set 20
    ((Codec.permutation n).put q⁻¹)

def emptySlots (s : State) :=
  s.reg 1 = [] ∧ emptyTable s ∧ s.reg 15 = [] ∧ s.reg 16 = [] ∧
    s.reg 18 = [] ∧ s.reg 19 = [] ∧ s.reg 20 = []

theorem sides_run (ps : List (Table n)) (p : Table n) (qs : List (Table n)) (q : Table n)
    (s : State) (w : Bits) (h : s.reg 0 = sideBits ps p ++ (sideBits qs q ++ w))
    (hd : s.reg 25 = ones n) (he : emptySlots s) :
    RunsTo sides s (pending ps p qs q (s.set 0 w)) (305*(n+1)^4*(ps.length+qs.length+2)) := by
  obtain ⟨h₁,lo,h₁₅,h₁₆,h₁₈,h₁₉,h₂₀⟩ := he
  have hr := (side_run true 19 (by decide) ps p s _ h hd lo h₁ h₁₅ h₁₉).seq
    (side_run false 20 (by decide) qs q _ w (by simp) (by simp [hd]) lo (by simp [h₁])
      (by simp [h₁₅]) (by simp [h₂₀]))
  simp (disch := decide) only [set_order, State.set_set, State.set_other, State.set_here,
    h₁₆,h₁₈,List.append_nil] at hr
  rw [pending,generators_records,List.reverse_append,generators_length,Nat.add_comm ps.length,
    ones_add]
  refine hr.mono ?_
  ring_nf
  omega

end GI.RAM.WindowInput.Pair
