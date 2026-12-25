module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Split
public import Isomorphism.First.Quartic.Ordinary.TableLocal.Question
public import Isomorphism.First.Quartic.Ordinary.TableLocal.Recovery

@[expose] public section

/-!
# A split question followed by a simultaneous lift

Both images are read from the same source generators. The transferred
question and the answer returned to the table engine follow their
prescribed order.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.ShortRead GI.Faithful GI.Tables
open GI.Faithful.Ordinary.Table.Local GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.TableLocal

variable {α : Type} {Γ : Context α} {x : α → Call}

theorem split (S : ∀ i, Split (x i).R)
    (data : Given Γ (fun i => (x i).R) S) (hp : ∀ i, (x i).T.Priced) (hd : ∀ i, (x i).mode = .split (S i))
    (hf : ∀ i, (x i).valid) (header : Word Γ (fun i => (x i).header)) :
    Handles Γ (fun i => (x i).session) (fun i => (x i).session.used (x i).inner) := by
  intro β Δ e addr he w hw word
  let z := fun i => (x (e i)).split_outlet (hp (e i)) (hd (e i)) (w i) (hw i)
  let q := fun i => (S (e i)).request (w i).val
  let a := fun i => (x (e i)).f (z i)
  have seen : Visible Δ (fun i => (x (e i)).R) (fun i => S (e i)) (fun i => (w i).val) :=
    ⟨data.pull e addr he,word⟩
  have read := Plays.ask ((header.pull e addr he).append seen.request)
    (fun i => (q i).wireReply (a i))
  have replay : Plays Δ (fun i => [(x (e i)).message (z i)])
      (fun i => (w i).val.problem.response (addAuxiliary (x (e i)).R (w i).val.extra)
        ((S (e i)).recover (w i).val (a i))) := by
    apply read.finish
    intro γ f got
    exact (seen.pull (Δ := Δ.reindex f) f id (fun _ _ => rfl)).recover
      (fun i => a (f i))
      (fun i => (x (e (f i))).split_accepted (hp _) (hd _) _ (hw _) (hf _)) got
  apply replay.congr
  · exact fun i => ((x (e i)).split_singleton (hp _) (hd _) _ (hw i)).symm
  · intro i
    exact congrArg ((w i).val.problem.response (addAuxiliary (x (e i)).R (w i).val.extra))
      ((x (e i)).split_translate (hp _) (hd _) _ (hw i)).symm

end GI.Quartic.TableRAM
