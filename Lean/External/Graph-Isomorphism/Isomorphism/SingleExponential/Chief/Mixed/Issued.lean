module

public import Isomorphism.SingleExponential.Chief.Mixed.Counters
public import Isomorphism.SingleExponential.Chief.Mixed.Restriction

@[expose] public section

/-!
# Each executed vector edge uses the restriction of its parent's action
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential

open Formula Image GI.RAM.ShortRead
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed

namespace Job

variable (j : Job)

def restriction (i : j.Index) (q : j.N.Vector j.z.p i) :=
  q.D.action = j.N.D.restriction (Y := j.N.A.complement (j.row i))
    (x := (⟨j.N.x,j.N.D.source_mem _ j.N.x⟩ :
      j.N.D.orbitSpan (j.N.A.complement (j.row i)) j.N.x)) rfl

private theorem projected {k : Job} (w : j.Q) (r : Vector.InheritedAction j.z.p j.N.D j.N.x w)
    (hk : j.project w = some k) :
    ∃ (i : j.Index) (q : j.N.Vector j.z.p i) (v : j.N.Valid j.z.p i q)
      (a : j.N.Coefficients j.z.p i q), k = j.below i q v a ∧ j.restriction i q := by
  rcases w with ⟨i,l,q|q|q|q⟩|q
  · exact False.elim (nomatch (show (none : Option Job) = some k from hk))
  · change j.lower i q = some k at hk
    unfold lower at hk
    split at hk
    · exact ⟨i,q,_,_,(Option.some.inj hk).symm,r⟩
    contradiction
  all_goals exact False.elim (nomatch (show (none : Option Job) = some k from hk))

theorem edge {k : Job} (h : k ∈ j.children) :
    ∃ (i : j.Index) (q : j.N.Vector j.z.p i) (v : j.N.Valid j.z.p i q)
      (a : j.N.Coefficients j.z.p i q), k = j.below i q v a ∧ j.restriction i q := by
  rw [j.schedule] at h
  obtain ⟨w,hw,hk⟩ := List.mem_filterMap.mp h
  unfold raw at hw
  have r := Vector.running_inherited j.N.R j.z.p j.N.D j.N.hc j.C.covers j.B.e
    j.N.a j.N.b j.N.x j.N.y (j.N.width j.A.W.e) j.z.widths.order j.extended w hw
  exact j.projected w r hk

variable (i : j.Index) (q : j.N.Vector j.z.p i) (v : j.N.Valid j.z.p i q)
    (a : j.N.Coefficients j.z.p i q)

theorem action_val (r : j.restriction i q)
    (g : (j.below i q v a).N.A.ambient) (y : (j.below i q v a).N.V) :
    ((j.below i q v a).N.D.action.act g y).val =
      j.N.D.action.act (j.N.A.included (j.row i) g) y.val := by
  change (q.D.action.act ((j.N.A.retainedEquiv (j.row i)).symm g) y).val = _
  rw [show q.D.action = _ from r]
  rfl

theorem child_genuine (r : j.restriction i q) (h : Mail.Genuine j.x) :
    Mail.Genuine (j.below i q v a).x := by
  intro f g y
  apply Subtype.ext
  rw [j.action_val i q v a r,j.action_val i q v a r,j.action_val i q v a r]
  erw [map_mul]
  exact h _ _ _

end Job

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential
