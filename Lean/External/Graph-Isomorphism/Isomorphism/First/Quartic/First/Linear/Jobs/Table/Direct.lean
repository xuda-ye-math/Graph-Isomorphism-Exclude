module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Adapter

@[expose] public section

/-!
# The ordinary table port

A reachable question passes the size test and emits one short message.
After the answer becomes available the port moves every generator into
the target numbering and performs the specified compression.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.ShortRead GI.Faithful GI.Tables
open GI.Faithful.Ordinary.Table GI.Quartic.OrdinaryRAM.Regular.Layers

theorem Mode.direct_eq {G : Type} [Group G] {d s : ℕ} {R : Numbered d s G}
    {j : Internal d} {F : Ordinary.Frame j} {c : Ordinary.Rules}
    {r : Rates} {t : Tables.Input G}
    (m : Mode R) (h : m.Supports F c r t) (b : Limits F c r R t) (hd : m = .direct) :
    m.adapt h = Ordinary.Table.convert b := by
  subst m
  rfl

namespace Call

variable (x : Call) (hp : x.T.Priced) (hd : x.mode = .direct)
    (w : x.Task) (hw : x.session.used x.inner w)

theorem limits (hd : x.mode = .direct) : Limits x.F x.c x.r x.R x.t := by
  have support := x.support
  rw [hd] at support
  exact support

def outlet (hp : x.T.Priced) (hd : x.mode = .direct) (w : x.Task) (hw : x.session.used x.inner w) :
    x.ShortTask :=
  ⟨request x.R w.val,allowed w (x.limits hd) (x.size hp w hw)⟩

include hp hd hw

theorem step :
    x.dispatch w = .charge (fee x.R w.val x.r.operation)
      (.ask (x.outlet hp hd w hw) fun z => .done (recover x.R w.val z)) := by
  have eq : x.dispatch w = Ordinary.Table.convert (x.limits hd) w :=
    congrFun (x.mode.direct_eq x.support (x.limits hd) hd) w
  rw [eq,Ordinary.Table.convert,dite_eq_left (x.size hp w hw)]
  rfl

theorem singleton :
    x.session.script w = [x.message (x.outlet hp hd w hw)] := by
  change ((x.dispatch w).requests x.f).map x.message = _
  rw [x.step hp hd w hw]
  rfl

theorem translate :
    x.session.f w = recover x.R w.val (x.f (x.outlet hp hd w hw)) := by
  change (x.dispatch w).run x.f = _
  rw [x.step hp hd w hw]
  rfl

theorem accepted (hf : x.valid) :
    (request x.R w.val).Good (x.f (x.outlet hp hd w hw)) := by
  apply x.sent hf w hw (x.outlet hp hd w hw)
  rw [x.step hp hd w hw]
  exact List.mem_cons_self ..

end Call

variable {α : Type} {Γ : Context α} {x : α → Call}

theorem direct (hp : ∀ i, (x i).T.Priced) (hd : ∀ i, (x i).mode = .direct)
    (hf : ∀ i, (x i).valid) (header : Word Γ (fun i => (x i).header)) :
    Handles Γ (fun i => (x i).session) (fun i => (x i).session.used (x i).inner) := by
  intro β Δ e addr he w hw word
  let z := fun i => (x (e i)).outlet (hp (e i)) (hd (e i)) (w i) (hw i)
  let q := fun i => request (x (e i)).R (w i).val
  let a := fun i => (x (e i)).f (z i)
  have parsed := parseShort (r := q) word
  have sh := shape (r := q) parsed.1 parsed.2
  have read := Plays.ask ((header.pull e addr he).append word)
    (fun i => (q i).wireReply (a i))
  have replay : Plays Δ (fun i => [(x (e i)).message (z i)])
      (fun i => (w i).val.problem.response (addAuxiliary (x (e i)).R (w i).val.extra)
        (recover (x (e i)).R (w i).val (a i))) := by
    apply read.finish
    intro γ f got
    exact returnWord (fun i => (x (e (f i))).R) (fun i => (w (f i)).val)
      ⟨sh.blocks.reindex f,sh.top.reindex f,sh.small.reindex f⟩ (fun i => a (f i))
      (fun i => (x (e (f i))).accepted (hp _) (hd _) _ (hw _) (hf _)) got
  apply replay.congr
  · exact fun i => ((x (e i)).singleton (hp _) (hd _) _ (hw i)).symm
  · intro i
    exact congrArg ((w i).val.problem.response (addAuxiliary (x (e i)).R (w i).val.extra))
      ((x (e i)).translate (hp _) (hd _) _ (hw i)).symm

end GI.Quartic.TableRAM
