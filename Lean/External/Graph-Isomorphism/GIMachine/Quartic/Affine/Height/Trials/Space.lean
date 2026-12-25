module

public import GIMachine.Quartic.Affine.Height.Trials.Node
public import GIMachine.First.Atom.Probe.Orbit
public import GIMachine.First.Affine.Chart.Locate.Order

@[expose] public section

/-!
# Word size of alternating trials

A stationary step keeps the original list. A proper step uses a
compressed piece with at most the square of the faithful degree
many generators. The trial number only decreases.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Trial.Node

open Formula Image Atom GI.Service GI.RAM.First.Affine.Chart.Locate

variable (z : Node)

theorem child_length (h : z.descend) : (z.child h).s.length ≤ z.v.n ^ 2 := by
  change (fullList _ (z.second h).gens (z.second h).generated).length ≤ _
  rw [fullList,liftList_length,← z.v.size]
  exact (z.second h).length

theorem fixed_degree (j : ℕ) : (advance^[j] z).v.n = z.v.n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',advance]
    split <;> exact ih

theorem budget (j : ℕ) :
    (advance^[j] z).k ≤ z.k ∧ (advance^[j] z).s.length ≤ z.s.length + z.v.n ^ 2 := by
  induction j with
  | zero => exact ⟨le_rfl,Nat.le_add_right _ _⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply',advance]
    split
    next h =>
      rw [dite_eq_left h]
      have short := (advance^[j] z).child_length h
      rw [fixed_degree] at short
      exact ⟨(Nat.sub_le _ 1).trans ih.1,short.trans (Nat.le_add_left _ _)⟩
    next h => rw [dite_eq_right h]; exact ih

def capacity := z.k + 1 + Probe.space z.v.n (z.s.length + z.v.n ^ 2)

theorem word_length (j : ℕ) : (advance^[j] z).word.length ≤ z.capacity := by
  rw [word,List.length_append,Codec.nat_length,capacity]
  have short := z.budget j
  refine Nat.add_le_add (Nat.add_le_add_right short.1 _) ?_
  have room := Probe.list_size ((advance^[j] z).s.map (advance^[j] z).v.act)
    (b := z.s.length + z.v.n ^ 2) (by rw [List.length_map]; exact short.2)
  exact room.trans_eq (congrArg (fun n => Probe.space n (z.s.length + z.v.n ^ 2))
    (z.fixed_degree j))

variable {α : Type} {Γ : Context α} (f : α → Node) (hw : Word Γ (fun a => (f a).word))

include hw

theorem fuel : Num Γ (fun a => (f a).k) :=
  hw.headField.congr fun _ => field_zero _ _

theorem generators : PermList Γ (fun a => (f a).s.map (f a).v.act) :=
  (hw.afterFields (Num.const Γ 1)).congr fun _ => Restrict.after_one _ _

theorem room (hn : Num Γ (fun a => (f a).v.n)) :
    Num Γ (fun a => (f a).capacity) := by
  have length := Probe.length (fun a => (f a).v) (fun a => (f a).s) (generators f hw)
  exact ((fuel f hw).add (Num.const Γ 1)).add (Probe.space_num hn (length.add (power hn 2)))

end GI.RAM.First.Quartic.Inflation.Affine.Height.Trial.Node
