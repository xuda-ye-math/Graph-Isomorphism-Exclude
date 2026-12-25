module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Listed
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Nested

@[expose] public section

/-!
# The primitive call on a strict overflow

The failing scan fixes the exact residual problem. Its acting group
is the child stabilizer. Its presentation is nested inside the root,
so the returned matrix result must first be restored by the original
translator.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Tables.Fixed
open Primitive.Labelled.Subsets (Place Permit RunsAt)

structure PrimitiveCase where
  x : Instance
  z : Target x
  large : x.d < z.focus.q
  failed : z.scan = none

namespace PrimitiveCase

variable (c : PrimitiveCase)

abbrev focus := c.z.focus
abbrev root := Row.root c.x.R
abbrev aligned := Row.aligned c.focus.p c.z.a c.focus.c c.focus.u
abbrev fixed := c.aligned.scope c.root
abbrev scope := c.aligned.nested c.root
abbrev base := c.scope.base
abbrev place : Place := ⟨c.x.session,c.x.pos,c.aligned.acting,c.scope⟩
abbrev cell := c.aligned.restricted c.root

abbrev block := Row.Enumeration.block c.x.R c.x.t c.focus.p c.z.a c.z.t.board.bounded
  (c.z.t.board.primitive c.z.large c.z.a) c.x.hg c.z.t.fixed c.large c.failed

abbrev solve : c.place.Cmd :=
  Row.Enumeration.primitive (a := Row.Enumeration.familyExponent) (Row.seed 0) c.x.hd c.x.main.aut c.scope c.x.t c.x.hk c.block c.cell

abbrev restore := c.aligned.restore c.root

theorem job : c.z.job = .charge c.z.price (c.solve.bind fun y => .done (c.restore y)) := by
  rw [c.z.dispatch_eq,Target.dispatch,Row.Enumeration.dispatch,dite_eq_right (Nat.not_le_of_lt c.large)]
  split
  · rename_i m hm
    exact (Option.some_ne_none _ (hm.symm.trans c.failed)).elim
  · rfl

theorem requested : c.z.job.requests c.x.f = c.solve.requests c.x.f := by
  rw [c.job,Query.requests,Query.requests_bind,Query.requests,List.append_nil]

theorem answer : c.z.job.run c.x.f = c.restore (c.solve.run c.x.f) := by
  rw [c.job,Query.run,Query.run_bind,Query.run]

theorem restore_eq (y : Answer c.aligned.acting) :
    (c.restore y).map (GeneratorCoset.project c.x.R.action) =
      Fixed.shift c.focus.raw.shift (y.map (GeneratorCoset.project c.base.action)) := by
  rw [restore,Aligned.restore,Fixed.shift_project]
  exact congrArg (Fixed.shift c.focus.raw.shift) (c.fixed.send_project y)

end PrimitiveCase

variable {α : Type} {Γ : Context α} {c : α → PrimitiveCase}

theorem restore (h : Given Γ (fun i => (c i).x) (fun i => (c i).z))
    (y : ∀ i, Answer (c i).aligned.acting)
    (v : Word Γ (fun i => (c i).place.wire (y i))) :
    Word Γ (fun i => (c i).x.session.reply ((c i).restore (y i))) := by
  have raw : Word Γ (fun i => (c i).focus.raw.encode ++ []) :=
    h.raw.congr (fun _ => (List.append_nil _).symm)
  have t := Adjusted.transporter_word raw
  apply (Adjusted.shift_word false h.size t v).congr
  intro i
  change Adjusted.shift false _ _ (Meet.tag ((y i).map (GeneratorCoset.project
    (c i).base.action))) = Meet.tag _
  rw [Adjusted.shift_eq,(c i).restore_eq]
  rfl


end GI.Quartic.TableRAM.Lifted
