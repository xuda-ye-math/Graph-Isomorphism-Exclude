module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.After

@[expose] public section

/-!
# From a component comparison to a compressed ambient coset
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


open Layers GI.FiniteAlgebra.Dispatch

namespace Source

variable (s : Source) (a b : s.Label)

abbrev componentView := (Jobs.cover s.N).comp (stabilizer a).subtype

theorem comparison_view : Jobs.cover (s.component a) = s.componentView a :=
  (s.view.child (componentRestriction s.N s.gamma s.task.leaf.simple s.task.leaf.positive a)).numbered_eq

theorem comparison_reply (c : s.Cell a) :
    Jobs.vectorReply (s.component a) c = Jobs.response (s.componentView a) c :=
  congrArg (fun f => Jobs.response f c) (s.comparison_view a)

abbrev alignedAnswer (c : s.Cell a) :=
  Result.shift (stabilizer a).subtype (s.align a b) c

end Source

namespace Origin

variable (z : Origin) (d : Delivery z.toSource) (a b : z.Label)

abbrev askPair := z.compareMark a (GI.Abelian.Types.column a z.v)
  (wanted a (z.align a b) z.target)

abbrev script := d.path (z.askPair a b)
abbrev raw : z.Cell a := d.answer (z.askPair a b)
abbrev cell := z.shortened (z.alignedAnswer a b (z.raw d a b))

theorem comparison_contract : ∃ c : z.Cell a,
    z.script d a b = [(vectorAsk (z.comparison a b),Jobs.response (z.componentView a) c)] ∧
    z.raw d a b = Linked.Input.clip z.capacity c := by
  obtain ⟨c,hc,he⟩ := d.compare a (GI.Abelian.Types.column a z.v)
    (wanted a (z.align a b) z.target)
  rw [z.comparison_reply a c] at hc
  exact ⟨c,hc,he⟩

end Origin

namespace Seen

variable {α : Type} {Γ : Formula.Context α} {u : α → Origin}
    (h : Seen Γ u) (d : ∀ i, Delivery (u i).toSource)

include h

variable (a b : ∀ i, (u i).Label)
    (ha : Word Γ (fun i => (u i).projection (a i)))
    (hb : Word Γ (fun i => (u i).projection (b i)))

include ha hb

theorem playComparison :
    Plays Γ (fun i => (u i).script (d i) (a i) (b i))
      (fun i => Jobs.response ((u i).componentView (a i)) ((u i).raw (d i) (a i) (b i))) := by
  choose c log answer using fun i => (u i).comparison_contract (d i) (a i) (b i)
  have q : Word Γ (fun i => vectorAsk ((u i).comparison (a i) (b i))) :=
    (Word.bit Γ true).append ((Word.bit Γ true).append
      ((Word.bit Γ false).append (h.comparisonWord a b ha hb)))
  have raw := Plays.ask q (fun i => Jobs.response ((u i).componentView (a i)) (c i))
  apply Plays.congr (l := fun i => [(vectorAsk ((u i).comparison (a i) (b i)),
    Jobs.response ((u i).componentView (a i)) (c i))])
    (u := fun i => Jobs.response ((u i).componentView (a i)) (Linked.Input.clip (u i).capacity (c i)))
    _ (fun i => (log i).symm)
    (fun i => congrArg (Jobs.response ((u i).componentView (a i))) (answer i).symm)
  apply raw.finish
  intro β e hc
  exact Response.clip (fun j => (u (e j)).componentView (a (e j))) (fun j => c (e j))
    (h.data.leaf.degree.reindex e) hc (h.data.leaf.degree.reindex e)

theorem playCell :
    Plays Γ (fun i => (u i).script (d i) (a i) (b i))
      (fun i => Jobs.vectorReply (u i).N ((u i).cell (d i) (a i) (b i))) := by
  have move := h.data.alignment a b ha hb
  apply (h.playComparison d a b ha hb).finish
  intro β e hc
  have shift := Solvable.shift (fun j => Jobs.cover (u (e j)).N)
    (fun j => (stabilizer (a (e j))).subtype)
    (fun j => (u (e j)).align (a (e j)) (b (e j)))
    (fun j => (u (e j)).raw (d (e j)) (a (e j)) (b (e j)))
    (h.data.leaf.degree.reindex e) (move.reindex e) hc
  exact (h.data.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).shorten _ shift

end Seen

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
