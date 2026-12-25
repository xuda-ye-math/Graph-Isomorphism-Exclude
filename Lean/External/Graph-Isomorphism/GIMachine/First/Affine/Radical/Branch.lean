module

public import GIMachine.First.Affine.Radical.Read
public import GIMachine.First.Affine.Radical.Perfect
public import GIMachine.First.Affine.Engine
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Choosing a restart or a new column

A perfect section adds its upper endpoint to the marker list and
replaces the current node by a relative centralizer. Otherwise the
upper endpoint becomes the base and the current node resets to the
ambient group. The centralizer computer is used only in the first case.
-/

namespace GI.RAM.First.Affine.RadicalRun

open Formula GI.Tables GI.Tables.Fixed

variable {d k a : ℕ} {x : ImageTask d k} (D : Joint.Locator d a 0)
    (s : Radical.State x a) (ht : s.base.group < s.current.group)

theorem next_record (hp : perfect s ht) :
    frame (next D s) = record s
      ((Radical.Column.locate D (step s ht hp)).1.centralize s.current) (growth s ht) := by
  rw [advancing D s ht]
  dsimp only [Radical.State.advance]
  unfold perfect growth at hp
  rw [dite_eq_left hp]
  rfl

theorem next_restart (hp : ¬ perfect s ht) :
    frame (next D s) = restart (growth s ht) := by
  rw [advancing D s ht]
  dsimp only [Radical.State.advance]
  unfold perfect growth at hp
  rw [dite_eq_right hp]
  rfl

section Words

variable {α β : Type} {Γ : Context α} {d : α → ℕ}
    {x : ∀ i, ImageTask (d i) 10} (r : Rates)
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (hc : CentralizerComputer r aut) (hd : ∀ i, 5 ≤ d i)
    (s : ∀ i, Radical.State (x i) a) (ht : ∀ i, (s i).base.group < (s i).current.group)

theorem reindex (h : Data Γ x) (e : β → α) :
    Data (Γ.reindex e) (fun j => x (e j)) :=
  ⟨h.toData.reindex e,h.degree.reindex e,h.measure.reindex e,h.scale.reindex e⟩

include hc in
theorem branch (h : Data Γ x)
    (hk : Image.Given Γ x (fun i => (s i).current))
    (hb : Image.Given Γ x (fun i => (s i).base))
    (hu : Image.Given Γ x (fun i => growth (s i) (ht i)))
    (hm : Word Γ (fun i => tail (s i))) :
    Word Γ (fun i => frame (next (locator r aut (hd i)) (s i))) := by
  let p := fun i => perfect (s i) (ht i)
  have test : Num Γ (fun i => Image.bit (p i)) := perfect_num h.toData hb hu
  refine Image.cases_word test ?_ ?_
  · let e := @Subtype.val α p
    have hc' := hc.run (fun j => hd (e j)) (fun j => x (e j))
      (fun j => (s (e j)).base) (fun j => growth (s (e j)) (ht (e j)))
      (fun j => (s (e j)).current) (fun j => step _ _ j.property)
      (reindex h e) (hb.reindex e) (hu.reindex e) (hk.reindex e)
    apply (record_word (s := fun j => s (e j)) hc' (hu.reindex e)
      (hb.reindex e) (hm.reindex e)).congr
    intro j
    exact (next_record _ (s (e j)) (ht (e j)) j.property).symm
  · let e := @Subtype.val α (fun i => ¬p i)
    apply (restart_word (h.toData.reindex e) (hu.reindex e)).congr
    intro j
    exact (next_restart _ (s (e j)) (ht (e j)) j.property).symm

end Words

end GI.RAM.First.Affine.RadicalRun
