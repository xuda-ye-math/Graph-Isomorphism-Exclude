module

public import GIReduce.Bound.Ordinary.Enlarge.Height
public import GITheory.Group.Height.Proper.Potential

@[expose] public section

/-!
# Pricing restoration columns by a common parent potential

The minimal source itself can be inexpensive, or a perfect layer
may account for its expense. In the second case the child is
charged to the quotient. No decision procedure for the cheaper
case is used by the restoration algorithm.
-/

namespace GI.Faithful.Linked.Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

open GI.Height

variable [Finite G] (z : GeneratorCoset x.grouped.P.hull) (b : ℝ)

def Affordable (j : Fin k) : Prop :=
  potential (x.Source j) ≤ b ∨
  ∃ (D : Subgroup (x.Source j)) (_ : D.Normal), x.Core j D ∧
    (Nontrivial (x.Source j ⧸ D) → potential (x.Source j ⧸ D) ≤ b)

theorem frame_potential (h : ∀ j, x.Minimal j → Nontrivial (x.Source j) → x.Affordable b j)
    (a : Fin (x.grouped.frame z).m) (ha : Nontrivial ((x.grouped.frame z).Part a)) :
    potential ((x.grouped.frame z).Part a) ≤ b := by
  obtain ⟨j,hj,nt,hh,hm,hq⟩ := x.frame_bound z a ha
  rcases h j hj nt with hb | ⟨D,hn,hc,hb⟩
  · exact (potential.mono ha hh hm).trans hb
  obtain ⟨nt',hh',hm'⟩ := hq D hc
  exact (potential.mono ha hh' hm').trans (hb nt')

theorem frame_drop (h : ∀ j, x.Minimal j → Nontrivial (x.Source j) → x.Affordable (b-1/512) j)
    (a : Fin (x.grouped.frame z).m) (ha : Nontrivial ((x.grouped.frame z).Part a)) :
    potential ((x.grouped.frame z).Part a) + 1/2^15 ≤ b := by
  linarith [x.frame_potential z _ h a ha]

end GI.Faithful.Linked.Presented
