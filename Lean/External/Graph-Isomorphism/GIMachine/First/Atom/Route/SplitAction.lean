module

public import GIMachine.First.Atom.Route.Iterate

@[expose] public section

/-!
# The two recursive actions on a stable set

The pointwise kernel decides which side carries the faithful action.
The returned list is used directly on a faithful slice, and elevated
from the pointwise kernel on a faithful complement.
-/

noncomputable section

namespace GI.RAM.First.Atom.Route

open GI.Service

namespace Stable

variable (v : View) (s : List v.G) (hs : listGroup s = ⊤)
    (p : v.X → Prop) [DecidablePred p] (h : v.D.Stable p)
    (hx : ∃ x, p x) (hy : ∃ y, ¬p y)

include hs in
theorem faithful (ht : Service.trivial (v.D.fixedPart s p)) :
    ∀ g, (∀ x, p x → v.D.ρ.act x g = x) → g = 1 := by
  intro g hg
  have hm := (v.D.fixedPart_iff s hs p g).mpr hg
  rw [(trivial_iff _).mp ht, Subgroup.mem_bot] at hm
  exact hm

abbrev kernel := listGroup (v.D.fixedPart s p)

include hs h in
theorem normal : (kernel v s p).Normal := by
  rw [kernel, v.D.fixedPart_eq s hs p h]
  infer_instance

theorem nontrivial (ht : ¬Service.trivial (v.D.fixedPart s p)) :
    Nontrivial (kernel v s p) :=
  (kernel v s p).nontrivial_iff_ne_bot.mpr (mt (trivial_iff _).mpr ht)

def complement : Domain (kernel v s p) {x // ¬p x} :=
  (v.D.restrict (kernel v s p)).remove p fun g =>
    (v.D.fixedPart_iff s hs p g.val).mp g.property

abbrev generators := fullList (kernel v s p) (v.D.fixedPart s p) rfl

theorem generated : listGroup (generators v s p) = ⊤ := fullList_eq _ _ _

variable [Nontrivial v.G]

def left (ht : Service.trivial (v.D.fixedPart s p)) : Job :=
  child (v.D.slice p h (faithful v s hs p ht)) s hs

def right (ht : ¬Service.trivial (v.D.fixedPart s p)) : Job :=
  letI := nontrivial v s p ht
  child (complement v s hs p) (generators v s p) (generated v s p)

include hx hy in
def route : Port v.n s.length := by
  if ht : Service.trivial (v.D.fixedPart s p) then
    refine Port.call (left v s hs p h ht) ?_ (le_max_left _ _)
    obtain ⟨y,hy⟩ := hy
    exact (Fintype.card_subtype_lt hy).trans_le v.size.le
  else
    refine Port.call (right v s hs p ht) ?_ ?_
    · obtain ⟨x,hx⟩ := hx
      have hlt : Fintype.card {x // ¬p x} < Fintype.card v.X :=
        Fintype.card_subtype_lt (not_not.mpr hx)
      exact hlt.trans_le v.size.le
    change (generators v s p).length ≤ _
    rw [generators,fullList,liftList_length]
    exact (v.D.reduce_bound _).trans
      ((Nat.pow_le_pow_left v.size.le 2).trans (le_max_right _ _))

def result := v.D.splitStable s hs p (recursive (Fintype.card v.X)) h hx hy

theorem left_gens (ht : Service.trivial (v.D.fixedPart s p)) :
    (result v s hs p h hx hy).gens =
      ((v.D.slice p h (faithful v s hs p ht)).piece s hs).gens := by
  unfold result Domain.splitStable
  rw [dite_eq_left ht]
  rfl

theorem right_gens (ht : ¬Service.trivial (v.D.fixedPart s p)) :
    letI := nontrivial v s p ht
    letI := normal v s hs p h
    (result v s hs p h hx hy).gens =
      (v.D.elevate s hs ((complement v s hs p).piece
        (generators v s p) (generated v s p))).gens := by
  unfold result Domain.splitStable
  rw [dite_eq_right ht]
  rfl

end Stable

end GI.RAM.First.Atom.Route
