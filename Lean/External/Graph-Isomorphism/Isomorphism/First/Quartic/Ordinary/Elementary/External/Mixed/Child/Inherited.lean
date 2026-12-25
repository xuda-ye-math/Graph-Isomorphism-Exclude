module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Child.Job
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Mail.Packet

@[expose] public section

/-!
# Inherited coefficient faithfulness and genuine right actions
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

namespace Hit

variable (u : Hit) (q : u.b.taskType)

theorem childFaithful : Span.Faithful (u.child q) := by
  intro a b h
  apply unop_injective
  apply Subtype.ext
  apply unop_injective
  apply LinearMap.ext
  intro v
  exact DFunLike.congr_fun h v

theorem action_val (g : (u.child q).N.A.ambient) (v : (u.child q).N.V) :
    ((u.child q).N.D.action.act g v).val =
    u.b.x.N.D.action.act (u.b.x.N.A.included u.b.I g) v.val := rfl

theorem childGenuine (h : Mail.Genuine u.b.x) : Mail.Genuine (u.child q) := by
  intro g f v
  apply Subtype.ext
  rw [u.action_val,u.action_val,u.action_val]
  erw [map_mul]
  exact h _ _ _

theorem coefficient_eq (r : Fin (u.child q).N.m) (s : Fin (u.child q).N.n) :
    (u.child q).coefficient r s =
      ((u.b.retainedRows q.1).get r).unop (u.b.subBasis s) :=
  congrArg (fun z : RowEnd (ZMod u.b.x.B.p) u.b.U => unop z (u.b.subBasis s)) (u.b.coeffAt q.1 r)

end Hit

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

