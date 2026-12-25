module

public import GIE.Labels.Program
public import GIE.Machine.Loop

@[expose] public section

/-!
# Generating the enumeration budget from the input alone

The tape holds a continuation bit, the counter, its factorial and a copy
of the original input. The counter reaches the boundary size even for
empty lists. No caller supplies a factorial or a time parameter.
-/

namespace GIE.Labels.Expansion

open GI GI.RAM GI.RAM.Formula GI.LogSquared.Feedback
open GI.RAM.First.Labels (Transform readNat)

def state (z : Instance) (i : ℕ) : Bits :=
  decide (i < z.b) :: (Codec.nat.put i ++ (Codec.nat.put i.factorial ++ z.input))

theorem state_length (z : Instance) (i : ℕ) :
    (state z i).length = i + i.factorial + z.size + 3 := by
  simp only [state, List.length_cons, List.length_append, Codec.nat_length, Instance.size]
  omega

variable {α : Type} {Γ : Context α} {z : α → Instance} {i : α → ℕ}

theorem make (hx : Word Γ (fun a => (z a).input)) (hi : Num Γ i)
    (hf : Num Γ (fun a => (i a).factorial)) :
    Word Γ (fun a => state (z a) (i a)) := by
  have hb := (read_input hx).1
  have flag := Word.iteLt hi hb (Word.bit Γ true) (Word.bit Γ false)
  apply (flag.append (hi.put.append (hf.put.append hx))).congr
  intro a
  simp only [state]
  split <;> rename_i h <;> simp [h]

theorem read (h : Word Γ (fun a => state (z a) (i a))) :
    Num Γ i ∧ Word Γ (fun a => Codec.nat.put (i a).factorial ++ (z a).input) :=
  readNat ((h.drop (Num.const _ 1)).congr fun _ => rfl)

theorem init : Transform Instance.input (fun z => state z 0) :=
  fun _ h => make h (Num.const _ 0) (Num.const _ 1)

abbrev Index := Σ z : Instance, Fin z.b

theorem next : Transform (fun q : Index => state q.1 q.2.val)
    (fun q => state q.1 (q.2.val+1)) := by
  intro α Γ e h
  obtain ⟨hi, hrest⟩ := read h
  obtain ⟨hf, hx⟩ := readNat hrest
  have step := hi.add (Num.const Γ 1)
  exact make hx step ((step.mul hf).congr fun _ => (Nat.factorial_succ _).symm)

theorem finish : Transform (fun z : Instance => state z z.b) Instance.result :=
  fun e h => padded_program e (read h).2

def size (z : Instance) := z.b.factorial + z.size

theorem pay_size : Paid size (fun _ => 0) Instance.size :=
  (Paid.input _ _).mono fun _ => Nat.le_add_left _ _

theorem pay_count : Paid size (fun _ => 0) Instance.b :=
  pay_size.mono Instance.b_le

theorem pay_state : Paid (fun q : Index => size q.1) (fun _ => 0)
    (fun q => (state q.1 q.2.val).length) := by
  apply (Machine.pull_paid ((pay_count.add (Paid.input size (fun _ => 0))).add
    (Paid.const _ _ 3)) (fun q : Index => q.1)).mono
  intro q
  rw [state_length]
  have h := Nat.factorial_le (Nat.le_of_lt q.2.isLt)
  have k := q.2.isLt
  unfold size
  omega

theorem implementation (k : ℕ) :
    Implements k size (fun _ => 0) Instance.input Instance.result := by
  have h₀ := Machine.transform (k := k) (y := fun z => state z 0) init pay_size
  have step := Machine.transform (k := k) (x := fun q : Index => state q.1 q.2.val)
    (y := fun q => state q.1 (q.2.val+1)) next pay_state
  have loop := Machine.iterate (w := state) pay_count step
    (fun _ _ h => decide_eq_true h) (fun z => decide_eq_false (Nat.lt_irrefl z.b))
  have expanded := Machine.compose h₀ loop
  exact Machine.compose expanded (Machine.transform (y := Instance.result) finish (Machine.output_paid expanded pay_size))

theorem runs :
    ∃ (p : Program) (a k : ℕ), ∀ z : Instance,
      RunsIn p z.input z.result (LogSquaredBudget a k (size z) 0) :=
  standalone (implementation 5) (fun _ => Nat.le_add_left _ _)

end GIE.Labels.Expansion
