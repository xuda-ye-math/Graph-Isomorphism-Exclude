module

public import GIE.Labels.Boundary
public import GIE.Candidates.Read
public import GIE.Machine.Relocate
public import GIE.Graphs.Padding

@[expose] public section

/-! # The interchangeable boundary-list port -/

noncomputable section
namespace GIE.Labels

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GI.LogSquared.Feedback

/-- A price is evaluated only in the time theorem, never supplied as an extra input. -/
structure Port where
  price : ℕ → ℕ
  answer : ∀ q : Instance, Candidate.Result q.b
  exact : ∀ q, answers (answer q) = {g | Matches q.left q.right g}
  short : ∀ q z, answer q = some z → z.generators.length ≤ q.b*q.b
  run : Routine 0 (fun q => price q.b) Instance.input (fun q => Candidate.record (answer q))

def enumeration (q : Instance) : Candidate.Result q.b :=
  (solve q.left q.right).1.map fun f => ⟨(solve q.left q.right).2.1,f⟩

theorem enumeration_exact (q : Instance) :
    answers (enumeration q) = {g | Matches q.left q.right g} := by
  have h := solve_correct q.left q.right
  unfold enumeration
  cases e : (solve q.left q.right).1 with
  | none =>
    exact Set.ext fun g => ⟨fun v => v.elim,fun v => ((h.2.1.mp e) ⟨g,v⟩).elim⟩
  | some f => exact (h.full e).1.symm

theorem enumeration_short (q : Instance) (z) (h : enumeration q = some z) :
    z.generators.length ≤ q.b*q.b := by
  obtain ⟨f,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact (solve_correct q.left q.right).2.2.1.1

def enumerated (q : Instance) := Candidate.record (enumeration q)

theorem mark_reply {l s : ∀ i, List (Map (n i))} (hn : Num Γ n)
    (a : PermList Γ l) (b : PermList Γ s) :
    Word Γ (fun i => Candidate.record ((l i).head?.map fun x => ⟨s i,x⟩)) := by
  have t := (first_word hn a).drop (Num.const Γ 1)
  apply (Word.iteEq a.count (Num.const Γ 0) (Word.bit Γ false)
    ((Word.bit Γ true).append (Word.append b t))).congr
  intro i
  cases l i with
  | nil => rfl
  | cons x xs =>
    rw [List.length_cons,ite_eq_right (Nat.succ_ne_zero _)]
    simp [Candidate.record,Solvable.reply,GeneratorCoset.project,Faithful.Payload.cosetCodec,
      Codec.option,Codec.answer,Codec.via,Codec.pair]

theorem finish_port : Transform (fun q => Expansion.state q q.b) enumerated := by
  intro α Γ f w
  obtain ⟨hcap,hw⟩ := readNat (Expansion.read (z := f) (i := fun i => (f i).b) w).2
  obtain ⟨hb,hX,hY⟩ := read_input hw
  have all := candidate_list hb hcap
  exact mark_reply hb (filter_hits hb all hX hY) ((filter_hits hb all hX hX).compressed hb)

open Expansion in
theorem paid_port : Implements 0 Expansion.size (fun _ => 0) Instance.input enumerated := by
    have h₀ := Machine.transform (k := 0) (y := fun z => state z 0) init pay_size
    have step := Machine.transform (k := 0) (x := fun q : Index => state q.1 q.2.val)
      (y := fun q => state q.1 (q.2.val+1)) next pay_state
    have loop := Machine.iterate (w := state) pay_count step
      (fun _ _ h => decide_eq_true h) (fun z => decide_eq_false (Nat.lt_irrefl z.b))
    have e := Machine.compose h₀ loop
    exact Machine.compose e (Machine.transform finish_port (Machine.output_paid e pay_size))

def firstPort : Port where
  price := Threshold.slow
  answer := enumeration
  exact := enumeration_exact
  short := enumeration_short
  run := by
    obtain ⟨p,a,b,run⟩ := paid_port
    refine ⟨p,b,a+2*b,fun q s hs hc => (run q s hs hc).mono ?_⟩
    apply (factorial_price q.size q.b a b).trans
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left _ (Threshold.square_padded _)))

end GIE.Labels
