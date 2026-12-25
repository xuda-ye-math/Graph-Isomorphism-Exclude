module

public import GIReduce.LogSquared.Coordinates.Locate
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Lines

@[expose] public section

/-!
# From invariant dual lines to local projections
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

namespace LineTable

variable {J : Type} [Group J] {Q : ProjectiveRight E J V} {s : List (Dual E V)}
    {b : ℕ} (h : FullList (dualAction Q) b s) {v : List V} (hv : Spans E v)

def ofDual : LineTable E V := ⟨v,s,hv,h.spans,h.nonzero,h.distinct⟩

theorem compatible (j : J) :
    (ofDual h hv).Compatible (ofDual h hv) (Q.act j) := by
  intro i
  obtain ⟨f,hf,he⟩ := h.acted (s.get_mem i) j
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hf
  obtain ⟨a,ha⟩ := span_singleton_eq_span_singleton.mp he.symm
  refine ⟨k,fun x hx => ?_⟩
  change s.get k (Q.act j x) = 0
  change (a : E) • (dualAction Q).act j (s.get i) = s.get k at ha
  change s.get i x = 0 at hx
  rw [← ha,LinearMap.smul_apply,dual_apply,LinearEquiv.symm_apply_apply,hx,smul_zero]

variable [FiniteDimensional E V] {r : List (Fourth E (Dual E V))} (hr : FourthLines Q r)
    {w : List (Fourth E V)} (hw : Spans E w)

noncomputable def refined : LineTable E (Fourth E V) :=
  ofDual (hr.paired Q) hw

theorem refined_size :
    (refined hr hw).forms.length ≤ (finrank E V)^(772+8*GI.CFSG.Scale.outerPower) :=
  (hr.paired Q).size

theorem refined_move (j : J) :
    (refined hr hw).Compatible (refined hr hw) ((projectiveFour Q).act j) :=
  compatible (hr.paired Q) hw j

end LineTable

end GI.LogSquared.Coordinates

