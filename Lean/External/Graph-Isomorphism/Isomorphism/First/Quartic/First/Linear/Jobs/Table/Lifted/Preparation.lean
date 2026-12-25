module

public import GIReduce.Vector.Homogeneous.Enumeration.Pack
public import GIMachine.First.Quartic.Radical.Prepare
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Prepare

@[expose] public section

/-!
# Computing the radical and its solvable interval

The projection records the full covering action. The image generator
list is compressed once more before the radical computation. Both
lists are retained in their respective order.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Preparation

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Tables.Fixed
open Primitive.Labelled.Subsets (Place Permit RunsAt)

variable {d a : ℕ} (r : Rates) (hd : 5 ≤ d) (aut : Simple.ExceptionalAut.{0} d a)
    (x : ImageTask d 10)

theorem empty_path (h : (Row.Enumeration.prepare r hd aut x).z.base.group ≤ (Node.bot x).group) :
    First.Quartic.series (Row.Enumeration.prepare r hd aut x).path = [false] := by
  rw [Row.Enumeration.prepare_result] at h
  unfold Row.Enumeration.prepare
  rw [dite_eq_left h]
  rfl

theorem strict_path (h : (Node.bot x).group < (Row.Enumeration.prepare r hd aut x).z.base.group) :
    First.Quartic.series (Row.Enumeration.prepare r hd aut x).path = First.Affine.series
      ((((Prefix.find r d a).splitter (Prefix.splitRates r a)).refineBelow x
          (Node.bot x) (Row.Enumeration.prepare r hd aut x).z.base h).1) := by
  have hn := h.not_ge
  rw [Row.Enumeration.prepare_result] at hn
  revert h
  unfold Row.Enumeration.prepare
  rw [dite_eq_right hn]
  intro _
  rfl

theorem result (F : Primitive.Abelian.Family a) :
    (Row.Enumeration.prepare r hd aut x).z = Affine.result r F hd x :=
  Row.Enumeration.prepare_result r hd aut x

section

variable {α : Type} {Γ : Context α} {d : α → ℕ} (hd : ∀ i, 5 ≤ d i)
    (aut : ∀ i, Simple.ExceptionalAut.{0} (d i) a) (x : ∀ i, ImageTask (d i) 10)

theorem profile (F : Primitive.Abelian.Family a) (h : Affine.Data Γ x) :
    Word Γ (fun i => Affine.profile (Row.Enumeration.prepare r (hd i) (aut i) (x i)).z.toState) := by
  apply ((Primitive.Abelian.radical r F).run hd x h).congr
  intro i
  rw [result r (hd i) (aut i) (x i) F]

theorem interval (h : Image.Data Γ x)
    (hp : Word Γ (fun i => Affine.profile (Row.Enumeration.prepare r (hd i) (aut i) (x i)).z.toState)) :
    Word Γ (fun i => First.Quartic.series (Row.Enumeration.prepare r (hd i) (aut i) (x i)).path) := by
  let z := fun i => (Row.Enumeration.prepare r (hd i) (aut i) (x i)).z
  let p := fun i => (z i).base.group ≤ (Node.bot (x i)).group
  have base : Image.Given Γ x (fun i => (z i).base) :=
    (Affine.Refine.split_node (U := fun i => (z i).base) h.size hp).1
  have test : Num Γ (fun i => Image.bit (p i)) := h.included base (Image.Data.bottom Γ x)
  refine Image.cases_word test ?_ ?_
  · exact (Word.bit _ false).congr (fun i =>
      (empty_path r (hd i.val) (aut i.val) (x i.val) i.property).symm)
  let e := @Subtype.val α (fun i => ¬p i)
  have ht : ∀ j, (Node.bot (x (e j))).group < (z (e j)).base.group :=
    fun j => lt_of_le_not_ge bot_le j.property
  have hw := Affine.Refine.ordered (fun j => x (e j))
    (fun _ => Prefix.jointRates r a) (fun _ => Prefix.splitRates r a)
    (fun j => (z (e j)).base) ht (fun j => (z (e j)).toState.small_uniform)
    (h.reindex e) (base.reindex e)
  exact hw.congr (fun j => (strict_path r (hd (e j)) (aut (e j)) (x (e j)) (ht j)).symm)

end

end GI.Quartic.TableRAM.Lifted.Preparation
