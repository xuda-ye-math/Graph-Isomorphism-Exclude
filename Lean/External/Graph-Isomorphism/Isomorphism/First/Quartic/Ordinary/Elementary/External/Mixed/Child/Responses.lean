module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Budget.Fields
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Align.Ready

@[expose] public section

/-!
# The ordered replies consumed by the intersection stage
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite


open ShortRead

namespace Hit

variable (u : Hit)

abbrev service := u.b.x.a.rowService u.b.i

abbrev issue (q : u.b.taskType) : u.b.x.N.Vector u.b.roll u.b.i :=
  u.b.E.issue u.b.trimMap u.b.source u.target rfl
    (u.b.family.commutes u.b.I (u.b.roll.atRow_mem u.b.i)) q

abbrev first (q : u.b.taskType) := (u.service (.inl (u.issue q))).down

abbrev answer (q : u.b.taskType) := (u.first q).answer

def response (q : u.b.taskType) := Pullback.reply (u.b.x.childAct u.b.i) (u.answer q)

def responses := u.b.taskList.map u.response

abbrev output := Pullback.reply u.b.x.act (u.ordinary.run u.service)

end Hit

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

