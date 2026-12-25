module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Child.Responses
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Child.Terms

@[expose] public section

/-!
# Recovering the bounded child and its registered basis
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

open ShortRead

namespace Hit

variable (u : Hit) (q : u.b.taskType)

theorem valid : u.b.x.N.Valid u.b.roll u.b.i (u.issue q) :=
  smaller_local u.b.roll u.b.x.N.D u.b.x.N.hc u.b.x.N.x u.b.i _ rfl

theorem standard : u.b.coeffBasis q.1 = u.b.x.N.canonical u.b.roll u.b.i (u.issue q) :=
  u.b.E.rowBasis_standard u.b.x.N.a u.b.x.b u.b.rs u.b.spans u.b.subBasis u.b.gs
    u.b.covers u.b.trimMap q.1

def child : Prime.Job :=
  ⟨u.b.x.B,⟨u.b.x.N.child u.b.roll u.b.i (u.issue q) (u.valid q) (u.b.coeffBasis q.1),
    (u.b.x.N.decreases u.b.x.a.C u.b.i).le.trans u.b.x.z.property⟩⟩

theorem lower : u.b.x.a.lower u.b.i (u.issue q) = some (u.child q).a :=
  u.b.x.a.lower_eq u.b.i (u.issue q) (u.valid q) (u.b.coeffBasis q.1) (u.standard q)

theorem response_eq : u.response q = (u.child q).a.reply := by
  let t : u.b.x.N.Detailed u.b.x.a.C :=
    ⟨.inl ⟨u.b.i,.inl (u.issue q)⟩,⟨u.valid q,u.b.coeffBasis q.1,u.standard q⟩⟩
  have ht := u.b.x.N.compute_eq u.b.x.a.C u.b.x.a.next t
  exact congrArg (fun r => Pullback.reply (u.b.x.childAct u.b.i) r.down.answer) ht.symm

theorem childGood (h : u.b.x.a.Good) : (u.child q).a.Good :=
  ⟨(u.b.x.N.decreases u.b.x.a.C u.b.i).le.trans h.1,
    Local.Policy.child _ _ h.2 u.b.x.a.C u.b.i _ _ _⟩

end Hit

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

