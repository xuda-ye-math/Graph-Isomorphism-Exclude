module

public import GITheory.Auxiliary.SingleExponential.Components.Orbit

@[expose] public section

/-!
# Exact translated entries

A movement includes both physical matrices for one transporter. Its
target is pulled back to the source rectangle. A later translate inside
the stabilizer is absorbed by a fresh pair of lifts on the same basis,
in the order dictated by the original product.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    [Finite W] [DecidableEq W]

variable {P R : Family F G W}

namespace Orbit

variable (o : Orbit P R)

theorem index (i : o.Index) : (o.K i).index = o.count := by
  let := MulAction.compHom o.Index o.action.toPerm
  have he : o.K i = MulAction.stabilizer G i := by
    ext g
    exact o.action.act_eq_iff i i g
  have full : MulAction.orbit G i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro j
    obtain ⟨g,hg⟩ := o.trans i j
    exact ⟨g⁻¹,(o.action.inv_toPerm_apply g i).trans hg⟩
  rw [he,MulAction.index_stabilizer,full]
  exact (Nat.card_congr (Equiv.Set.univ _)).trans (Nat.card_fin _)

structure Movement (i j : o.Index) where
  z : G
  moved : o.action.act i z = j
  p : Wˣ
  r : Wˣ
  right : P.allows z p
  left : R.allows z r

namespace Movement

variable {o} {i j : o.Index} (a : o.Movement i j)

abbrev target (y : W) := a.r.val * o.value y j * (a.p⁻¹).val

def localSet (x y : W) :=
  solutions (P.reindex (o.K i).subtype) (R.reindex (o.K i).subtype) (o.value x i) (a.target y)

theorem target_mem {V : Submodule F W} (h : Invariant P R V)
    {y : W} (hy : y ∈ V) : a.target y ∈ o.space V i := by
  have e : (motion P R).act (o.addr i) a.z = o.addr j :=
    (o.carries i a.z).trans (congrArg o.addr a.moved)
  simpa only [inv_inv] using! h.transfer (((motion P R).act_eq_iff _ _ _).mp e)
    (P.inverse a.right) (R.inverse a.left) (h.cut_mem (o.addr j) hy)

theorem membership (x y : W) (k : o.K i) :
    k ∈ a.localSet x y ↔ k.val*a.z ∈ o.table x y i j := by
  have moved : o.action.act i (k.val*a.z) = j := by
    rw [o.action.act_mul,show o.action.act i k.val = i from k.property,a.moved]
  change k ∈ solutions _ _ _ _ ↔ _ ∧ k.val*a.z ∈ solutions P R (o.value x i) (o.value y j)
  rw [reindex_iff,tail_iff a.right a.left,and_iff_right moved]
  rfl

theorem restore (x y : W) :
    (fun k : o.K i => k.val * a.z) '' a.localSet x y = o.table x y i j := by
  ext g
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact (a.membership x y k).mp hk
  intro hg
  have hk : g*a.z⁻¹ ∈ o.K i := by
    change o.action.act i (g*a.z⁻¹) = i
    rw [o.action.act_mul,hg.1]
    exact (o.action.act_eq_iff _ _ _).mp a.moved
  refine ⟨⟨_,hk⟩,(a.membership _ _ _).mpr ?_,inv_mul_cancel_right _ _⟩
  exact (show g*a.z⁻¹*a.z ∈ o.table x y i j by rwa [inv_mul_cancel_right])

theorem fresh (x y : W) (K : Subgroup (o.K i)) (t : o.K i) {p r : Wˣ}
    (hp : P.allows t.val p) (hr : R.allows t.val r) :
    solutions (P.reindex ((o.K i).subtype.comp K.subtype))
      (R.reindex ((o.K i).subtype.comp K.subtype)) (o.value x i)
      (r.val * a.target y * (p⁻¹).val) =
    {k : K | (k.val.val*t.val)*a.z ∈ o.table x y i j} := by
  ext k
  rw [reindex_iff]
  change _ ↔ (k.val*t).val*a.z ∈ o.table x y i j
  rw [← a.membership,localSet,reindex_iff]
  change k.val.val ∈ solutions _ _ _ _ ↔ k.val.val*t.val ∈ solutions _ _ _ _
  rw [tail_iff hp hr]

theorem fresh_target (y : W) (p r : Wˣ) :
    r.val * a.target y * (p⁻¹).val = (r*a.r).val * o.value y j * ((p*a.p)⁻¹).val := by
  simp only [target,mul_inv_rev,Units.val_mul,mul_assoc]

end Movement
end Orbit
end GI.Auxiliary.SingleExponential.Components
