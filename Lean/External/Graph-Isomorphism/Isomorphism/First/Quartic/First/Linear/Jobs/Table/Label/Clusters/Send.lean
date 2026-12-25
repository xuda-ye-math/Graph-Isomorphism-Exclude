module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Match

@[expose] public section

/-!
# Sending and receiving the unique short request

Both numbered cosets are prepared in the local scope. Their rebased
representations are equal as physical words. A good reply then gives
the same word on reading it back to the local scope, so the ordinary
zeroth-coordinate projection applies.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Clusters

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Fixed
open Interpreter (Access Leaf)
open Subsets (Place Permit RunsAt)

namespace Fibre

variable (x : Fibre) (h : x.q ≤ x.D.x.d) (a : x.grid.Assignment)

abbrev wreath := x.z.p.P.request x.D.base x.a x.z.padded x.u h a
abbrev sent := Rebase.sent x.D.S (x.wreath h a)

abbrev request :=
  x.D.S.shortRequest x.D.x.r x.D.x.t x.z.p.P x.a x.z.padded x.u h a

abbrev send :=
  x.D.S.shortSend x.D.x.r x.D.x.t x.z.p.P x.a x.z.padded x.u h a

theorem tag : SessionPort.tag x.D.x (x.sent h a) = x.request h a :=
  Subtype.ext (Rebase.question x.D.S (x.wreath h a))

theorem one : x.D.visible (x.send h a) = x.D.x.script (x.request h a) := by
  change [x.request h a].flatMap x.D.x.script = _
  rw [List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem left :
    Blocks.left (Blocks.inspect (x.filled a).encode) =
      Pullback.coset (Blocks.number x.D.x.R (x.sent h a).q) (x.sent h a).left := by
  have rep : Blocks.Represents x.D.base a (x.filled a) := ⟨rfl,fun _ _ => rfl⟩
  rw [Blocks.inspect_eq]
  exact rep.left_eq.trans (Rebase.request_word x.D.S (x.wreath h a) a.coset).symm

theorem right :
    Blocks.right (Blocks.inspect (x.filled a).encode) =
      Pullback.coset (Blocks.number x.D.x.R (x.sent h a).q) (x.sent h a).right := by
  rw [Blocks.inspect_eq]
  exact (Blocks.right_eq x.D.base x.z.p.P x.a x.u (x.filled a) rfl rfl).trans
    (Rebase.request_word x.D.S (x.wreath h a) (x.z.p.P.right x.D.base x.a x.u)).symm

abbrev answer :=
  x.D.S.readReply (x.wreath h a).overBase (x.D.x.f (x.request h a))

theorem recover (good : (x.request h a).val.Good x.D.x.s (x.D.x.f (x.request h a))) :
    x.D.x.response (SessionPort.tag x.D.x (x.sent h a)) =
      (x.wreath h a).overBase.problem.response
        (addAuxiliary x.D.base (x.wreath h a).overBase.extra) (x.answer h a) := by
  rw [x.tag h a]
  exact Rebase.response x.D.S (x.wreath h a) (x.D.x.f (x.request h a)) good

end Fibre

variable {α : Type} {Γ : Context α} {x : α → Fibre}

theorem Enabled.send (k : Enabled Γ x) (h : ∀ i, (x i).q ≤ (x i).D.x.d)
    (a : ∀ i, (x i).grid.Assignment) (word : Word Γ (fun i => ((x i).filled (a i)).encode))
    (live : Permit Γ (fun i => (x i).D) (fun i => (x i).send (h i) (a i))) :
    RunsAt Γ (fun i => (x i).D) (fun i => (x i).send (h i) (a i)) := by
  let w := fun i => (x i).sent (h i) (a i)
  have view := Blocks.readable word
  have active : ∀ i, (x i).D.used ((x i).send (h i) (a i)) (SessionPort.tag (x i).D.x (w i)) := by
    intro i
    dsimp only [w]
    rw [(x i).tag]
    exact List.mem_cons_self ..
  have call := live.send (Δ := Γ) id ⟨id,fun _ _ => rfl⟩ w active k.arity
    ((Blocks.left_word view).congr (fun i => (x i).left (h i) (a i)))
    ((Blocks.right_word view).congr (fun i => (x i).right (h i) (a i)))
  have read := call.finish (v := fun i => (x i).D.out ((x i).send (h i) (a i))) (by
    intro β e ans
    exact wreathRecover (fun i => (x (e i)).D.base)
      (fun i => (x (e i)).wreath (h (e i)) (a (e i)))
      (k.size.reindex e) (k.arity.reindex e)
      (fun i => (x (e i)).answer (h (e i)) (a (e i)))
      (ans.congr (fun i => (x (e i)).recover _ _ (live.good (e i) _ (List.mem_cons_self ..)))))
  apply read.congr _ (fun _ => rfl)
  intro i
  exact (congrArg (x i).D.x.script ((x i).tag (h i) (a i))).trans
    ((x i).one (h i) (a i)).symm

end GI.Quartic.TableRAM.Primitive.Labelled.Clusters

