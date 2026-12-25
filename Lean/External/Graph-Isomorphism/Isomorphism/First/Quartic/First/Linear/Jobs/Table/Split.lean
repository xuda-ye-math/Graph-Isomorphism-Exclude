module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Adapter

@[expose] public section

/-!
# The split table port

A reachable question passes the size test and emits one short message.
The routed message now uses the top and local images. The occurrence
order and the reply returned by the adapter remain literal.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.ShortRead GI.Faithful GI.Tables
open GI.Faithful.Ordinary.Table.Local GI.Quartic.OrdinaryRAM.Regular.Layers

theorem Mode.split_eq {G : Type} [Group G] {d s : ℕ} {R : Numbered d s G}
    {j : Internal d} {F : Ordinary.Frame j} {c : Ordinary.Rules}
    {r : Rates} {t : Tables.Input G}
    (m : Mode R) (h : m.Supports F c r t) {S : Split R} (b : Limits F c r S t) (hd : m = .split S) :
    m.adapt h = Ordinary.Table.Local.convert b := by
  subst m
  rfl

namespace Call

variable (x : Call) {S : Split x.R} (hp : x.T.Priced) (hd : x.mode = .split S)
    (w : x.Task) (hw : x.session.used x.inner w)

theorem split_limits (hd : x.mode = .split S) : Limits x.F x.c x.r S x.t := by
  have support := x.support
  rw [hd] at support
  exact support

def split_outlet (hp : x.T.Priced) (hd : x.mode = .split S) (w : x.Task) (hw : x.session.used x.inner w) :
    x.ShortTask :=
  ⟨S.request w.val,allowed w (x.split_limits hd) (x.size hp w hw)⟩

include hp hd hw

theorem split_step :
    x.dispatch w = .charge (S.fee w.val x.r.operation)
      (.ask (x.split_outlet hp hd w hw) fun z => .done (S.recover w.val z)) := by
  have eq : x.dispatch w = Ordinary.Table.Local.convert (x.split_limits hd) w :=
    congrFun (x.mode.split_eq x.support (x.split_limits hd) hd) w
  rw [eq,Ordinary.Table.Local.convert,dite_eq_left (x.size hp w hw)]
  rfl

theorem split_singleton :
    x.session.script w = [x.message (x.split_outlet hp hd w hw)] := by
  change ((x.dispatch w).requests x.f).map x.message = _
  rw [x.split_step hp hd w hw]
  rfl

theorem split_translate :
    x.session.f w = S.recover w.val (x.f (x.split_outlet hp hd w hw)) := by
  change (x.dispatch w).run x.f = _
  rw [x.split_step hp hd w hw]
  rfl

theorem split_accepted (hf : x.valid) :
    (S.request w.val).Good (x.f (x.split_outlet hp hd w hw)) := by
  apply x.sent hf w hw (x.split_outlet hp hd w hw)
  rw [x.split_step hp hd w hw]
  exact List.mem_cons_self ..

end Call

end GI.Quartic.TableRAM
