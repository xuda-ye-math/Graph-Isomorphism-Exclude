module

public import GIMachine.First.Quartic.Radical.Result
public import GIMachine.First.Affine.Refine.Program

@[expose] public section

/-!
# Emitting the lower interval

A trivial radical is recorded by a counted empty list. Otherwise the
ordered refinement enumerates only the solvable interval. Both branches
use the same format for the ordered profile that follows the list.
-/

namespace GI.RAM.First.Quartic

open Formula GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {d : ℕ} {x : ImageTask d 10} {U : Node x}

def series : Interval x U → Bits
  | .empty _ => [false]
  | .nonempty t => Affine.series t

def description (y : Prepared x) :=
  Codec.nat.put x.b ++ (series y.path ++ Affine.profile y.z.toState)

variable (r : Rates)

theorem empty_path (x : ImageTask d 10)
    (h : (prepare r x).z.base.group ≤ (Node.bot x).group) :
    series (prepare r x).path = [false] := by
  rw [prepare_result] at h
  unfold prepare
  rw [dite_eq_left h]
  rfl

theorem strict_path (x : ImageTask d 10)
    (h : (Node.bot x).group < (prepare r x).z.base.group) :
    series (prepare r x).path =
      Affine.series ((((AtomSearch.search r d 10).splitter (splitRates r)).refineBelow
        x (Node.bot x) (prepare r x).z.base h).1) := by
  have hn := h.not_ge
  rw [prepare_result] at hn
  revert h
  unfold prepare
  rw [dite_eq_right hn]
  intro _
  rfl

section Formula

variable {α : Type} {Γ : Context α} {d : α → ℕ} (x : ∀ i, ImageTask (d i) 10)

theorem interval_word (h : Image.Data Γ x)
    (hp : Word Γ (fun i => Affine.profile (prepare r (x i)).z.toState)) :
    Word Γ (fun i => series (prepare r (x i)).path) := by
  let z := fun i => (prepare r (x i)).z
  have base : Image.Given Γ x (fun i => (z i).base) :=
    (Affine.Refine.split_node (U := fun i => (z i).base) h.size hp).1
  let p := fun i => (z i).base.group ≤ (Node.bot (x i)).group
  have test : Num Γ (fun i => Image.bit (p i)) := h.included base (Image.Data.bottom Γ x)
  refine Image.cases_word test ?_ ?_
  · exact (Word.bit _ false).congr (fun i => (empty_path r (x i.val) i.property).symm)
  · let e := @Subtype.val α (fun i => ¬p i)
    have ht : ∀ j, (Node.bot (x (e j))).group < (z (e j)).base.group :=
      fun j => lt_of_le_not_ge bot_le j.property
    have hw := Affine.Refine.ordered (fun j => x (e j)) (fun _ => r) (fun _ => splitRates r)
      (fun j => (z (e j)).base) ht (fun j => (z (e j)).toState.small_uniform)
      (h.reindex e) (base.reindex e)
    exact hw.congr (fun j => (strict_path r (x (e j)) (ht j)).symm)

theorem prepared_word (hd : ∀ i, 5 ≤ d i) (h : Affine.Data Γ x)
    (hP : Num Γ (fun i => GI.Quartic.requestScale (d i))) :
    Word Γ (fun i => description (prepare r (x i))) := by
  have hp := radical_word r hd x h hP
  exact h.size.put.append ((interval_word r x h.toData hp).append hp)

end Formula

end GI.RAM.First.Quartic
