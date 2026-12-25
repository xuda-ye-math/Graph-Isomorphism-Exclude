module

public import GIE.Labels.Enumeration
public import GIE.Labels.Compare
public import GIMachine.First.Atom.Probe.Regular.Elements
public import GIMachine.First.Atom.Probe.Lists
public import GIMachine.Quartic.Affine.Short.Swaps
public import GIMachine.Quartic.Aligned.Common.Stabilizers

@[expose] public section

/-!
# Filtering the factorial enumeration

This stage receives the unary enumeration budget. The caller constructs it
from the point count and pays for the expansion independently.
-/

noncomputable section

namespace GIE.Labels

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.Quartic.Aligned.Common (plain plain_list)
open GI.RAM.First.Quartic.Inflation.Affine.ShortDomain (swaps)
open GI.RAM.First.Labels (Transform readNat)

variable {α : Type} {Γ : Context α} {b : α → ℕ}
  {X Y : (a : α) → List (Row (b a))} {l : (a : α) → List (Map (b a))}

theorem plain_visible (h : PermList Γ l) :
    PermList Γ (fun a => (l a).map (plain (b a)).act) :=
  Word.congr h fun _ => congrArg (Codec.permutation _).list.put (plain_list ..).symm

theorem candidate_list (hb : Num Γ b) (hn : Num Γ (fun a => (b a).factorial)) :
    PermList Γ (fun a => candidates (b a)) := by
  apply Word.congr (Atom.Probe.Regular.elements (fun a => plain (b a))
    (fun a => Tables.swaps (b a)) (fun a => (b a).factorial) hb
    (plain_visible (swaps hb)) hn (fun a => (swap_count (b a)).le))
  intro a
  exact congrArg (Codec.permutation _).list.put (plain_list ..)

theorem filter_hits (hb : Num Γ b) (hc : PermList Γ (fun a => candidates (b a)))
    (hX : ReadList Γ X) (hY : ReadList Γ Y) :
    PermList Γ (fun a => hits (X a) (Y a)) := by
  classical
  let k := fun a => (candidates (b a)).length
  let p := fun a (f : Map (b a)) => decide (Matches (X a) (Y a) f)
  have entry := (hc.liftFin k).get (hb.liftFin k) (i := fun z => z.2) (Num.finIndex Γ k)
  have test := matches_bit (hb.liftFin k) (hX.liftFin k) (hY.liftFin k) entry
  apply Word.congr (Atom.Probe.filter (fun a => plain (b a))
    (fun a => candidates (b a)) p hb (plain_visible hc) (test.congr ?_))
  · intro a
    exact congrArg (Codec.permutation _).list.put (plain_list ..)
  · intro z
    simp only [p, decide_eq_true_eq]

theorem first_word (hb : Num Γ b) (h : PermList Γ l) :
    Word Γ (fun a => (Codec.answer (b a)).put (l a).head?) := by
  have data := (Atom.Probe.first h hb).data
  apply (Word.iteEq h.count (Num.const _ 0) (Word.bit Γ false)
    ((Word.bit Γ true).append data)).congr
  intro a
  cases l a with
  | nil => rfl
  | cons x xs =>
    rw [List.length_cons, ite_eq_right (Nat.succ_ne_zero _)]
    change [true] ++ ((Codec.permutation _).put x ++ []) = _
    rw [List.append_nil]
    rfl

theorem solve_word (hb : Num Γ b) (hn : Num Γ (fun a => (b a).factorial))
    (hX : ReadList Γ X) (hY : ReadList Γ Y) :
    Word Γ (fun a => (Codec.fullReply (b a)).put (solve (X a) (Y a))) := by
  have all := candidate_list hb hn
  have answer := first_word hb (filter_hits hb all hX hY)
  have left := (filter_hits hb all hX hX).compressed hb
  have right := (filter_hits hb all hY hY).compressed hb
  exact answer.append (Word.append left right)

def Instance.padded (z : Instance) := Codec.nat.put z.b.factorial ++ z.input

def Instance.result (z : Instance) := (Codec.fullReply z.b).put (solve z.left z.right)

theorem padded_program : Transform Instance.padded Instance.result := by
  intro α Γ e h
  obtain ⟨hcap, hx⟩ := readNat h
  obtain ⟨hb, hX, hY⟩ := read_input hx
  exact solve_word hb hcap hX hY

end GIE.Labels
