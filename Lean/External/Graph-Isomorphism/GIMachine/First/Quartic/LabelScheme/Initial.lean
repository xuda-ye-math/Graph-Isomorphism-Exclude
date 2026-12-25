module

public import GIMachine.First.Quartic.LabelScheme.Source
public import GIMachine.First.Quartic.LabelScheme.Visible

@[expose] public section

/-!
# Initializing the bisection stack

All letters are active. The input names may be longer than a compressed
name, so the bound adds their original lengths to the two limits used
by later steps.
-/

namespace GI.RAM.First.Quartic.LabelScheme.Source

open Formula First.Labels

variable {α : Type} {Γ : Context α} {e : α → Source}

theorem visible (h : Word Γ (fun i => (e i).input)) :
    Visible Γ (fun i => (e i).part) := by
  obtain ⟨hw,hr⟩ := readNat h
  obtain ⟨hs,hx⟩ := readPair hr
  have seen : Seen Γ (fun i => (e i).basis) := Seen.read (hw.put.append hs)
  obtain ⟨ha,hc⟩ := readPair hx
  exact ⟨seen,SetWord.full seen.points.degree,ha,hc⟩

private theorem square {k : α → ℕ} (h : Num Γ k) :
    Num Γ (fun i => k i ^ 2) := (h.mul h).congr (fun _ => (pow_two _).symm)

theorem capacity (h : Visible Γ (fun i => (e i).part)) :
    Num Γ (fun i => (e i).basis.k) :=
  (((square h.seen.points.size).add h.seen.limit).add h.actors.length).add h.common.length

theorem room (h : Visible Γ (fun i => (e i).part)) :
    Num Γ (fun i => (e i).basis.room) := by
  have hs := (readNat h.seen.wire).2.length
  have hn := h.seen.points.degree
  have hg := Atom.Probe.space_num h.seen.points.size (capacity h)
  exact (Num.const Γ 32).mul
    (((((hs.add h.seen.limit).add hn).add (Num.const _ 1)).add (hn.mul hn)).add hg)

theorem weight (h : Visible Γ (fun i => (e i).part)) :
    Num Γ (fun i => (e i).initial.weight) :=
  (square h.active.card).mul (square h.occupied.card)

end GI.RAM.First.Quartic.LabelScheme.Source
