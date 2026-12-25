module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Channel

@[expose] public section

/-!
# The occurrence map from internal rows to projected calls

Every reached request satisfies the degree and auxiliary bounds.
The agreement of projected answers then gives validity for each row.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Tables.Fixed GI.Tables.Fixed.Quartic

namespace Channel

variable (x : Channel)

theorem safe : Guarded x.d x.μ x.inner.plan :=
  Row.Enumeration.program_safe (Row.Enumeration.service (Row.seed 0) x.hd x.main.aut) x.R x.t x.hd
    (Nat.le_add_right _ _) x.hg x.hv

theorem path_eq : x.path = (x.translated.requests x.service).map x.sent := by
  erw [path,x.body,Relabel.requests]
  rfl

theorem projected (h : x.sound) (w : x.Ask) (hw : w ∈ x.translated.requests x.service) :
    Projected x.s x.μ w.val (x.service w) := by
  have active : x.reached (x.sent w) := by
    rw [reached,x.path_eq]
    exact List.mem_map_of_mem (f := x.sent) hw
  exact h _ active

theorem valid (h : x.sound) : x.inner.session.valid x.inner.plan :=
  fun q hq => (Translate.Enumeration.exact _ x.service x.safe (x.projected h) q hq).1

theorem fits (h : x.sound) (q : x.Request) (hq : x.inner.session.used x.inner.plan q) :
    Fits x.d q.val :=
  (Translate.Enumeration.exact _ x.service x.safe (x.projected h) q hq).2

theorem path_inner :
    x.translated.requests x.service =
      (x.inner.plan.requests x.inner.f).flatMap (fun q => (x.expand q).requests x.service) :=
  Query.requests_substitute _ _ _

theorem log_eq : x.log = x.inner.session.visible x.inner.plan := by
  rw [log,x.path_eq,x.path_inner,List.flatMap_map,List.flatMap_assoc]

theorem answer_eq : x.answer = x.inner.session.result x.inner.plan := by
  erw [answer,x.body,Relabel.result]
  change GI.RAM.ShortRead.Pullback.reply x.R.action (x.translated.run x.service) = _
  erw [translated,Translate.Enumeration.apply,Query.run_substitute]

end Channel

end GI.Quartic.TableRAM.Lifted
