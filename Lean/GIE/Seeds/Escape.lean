module

public import GIE.Seeds.Marginals
public import GIE.Seeds.Collisions

@[expose] public section

/-! # An unused hinge at a purported maximum -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

variable {P} {k : ℕ} {a b d : Triple n} {L : Finset (Triple n)}

/-- Fix all three pair colors. This makes the projection onto each leg
uniform even when the two leg lengths differ by one. -/
theorem Hinge.escape (h : P.Hinge k a) (s : P.Minimum k) (o : P.Plan k L)
    (ht : 144*(scale P.h)^2*P.h ≤ P.t) : ¬P.Stuck k L := by
  intro full
  have z := h.long
  have d : P.h^2 ≤ scale P.h := Nat.le_mul_of_pos_left _ (by decide)
  obtain ⟨pairs,sides,centers⟩ := reserves P.hh P.blocks_pos d ht (o.bound s) (h.capacity s)
  have path : P.Go k a.1 a.2.1 := by
    have t := h.front.append h.back.swap
    rwa [Nat.sub_add_cancel (Nat.div_le_self _ _)] at t
  have bad := o.collisions s h.across path pairs
  have used := (P.projects₂ a.2.1 (pivot a)).lift (P.pos _ _) (thin centers)
  have left := h.first.rare s (by omega) (by omega) z o sides
  have right := h.second.rare s (by omega) (by omega) z o sides
  obtain ⟨b,t,l,r,f,g⟩ := Counting.rare_escape
    ((P.endpoints a).lift (P.available _ _ _) bad)
    ((P.endPivot a).lift (P.available _ _ _) used)
    ((P.startPivot a).lift (P.available _ _ _) left)
    ((P.endPivot a).lift (P.available _ _ _) right)
  exact (((full b (h.moved t)).resolve_left l).resolve_left r).elim f g

theorem impossible (P : Setup n) (ht : 144*(scale P.h)^2*P.h ≤ P.t) : False := by
  obtain ⟨k,x,y,m,a,p⟩ := P.shortest
  obtain ⟨z,q⟩ := hinge a p (apart p a (short_scale P.hh ht))
  obtain ⟨L,o,h⟩ := maximal P k
  exact q.escape m o ht h

end Setup

end GIE.Seeds
