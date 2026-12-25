module

public import GITheory.Group.Height.Coarse
public import GITheory.Group.Height.Giant.Projection

@[expose] public section

/-!
# Strict decrease for a proper nonalternating type-II projection

In the large-factor branch the single simple witness and its upper
quotient use the larger of their two heights. Only the derived steps
below the witness are added. The outer action enters through the height
of its actual image.
-/

namespace GI.Height

open Simple ChiefStep

variable {G T : Type} [Group G] [Finite G] [Group T] [Finite T]
    [IsSimpleGroup T] [Group.IsPerfect T] {a e : ℕ}

theorem At.single (F : Subgroup G) [F.Normal] [IsSimpleGroup F] [Group.IsPerfect F]
    (ha : At a (G ⧸ F)) (he : TypeI F → Subgroup.derivedSeries (Outer F) e = ⊥) :
    At (max (1+a) (price F+e)) G := by
  exact At.single_of_fits F ha (fun hi => OuterBudget.Fits.of_derived (he hi))

theorem proper_nonalt_of_estimates
    (main : CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)
    (ho : ¬ 5 ≤ letters T) (ht : ¬ TypeI T)
    (H : Subgroup (MulAut T)) (hm : ¬ inner T ≤ H) :
    height H < price T := by
  rcases Giant.projection H main estimates ho ht hm with hc|⟨A,B,_,_,h,q,e,hd,he,hq,hp⟩
  · exact hc
  have := h.simple
  have := h.perfect
  have := section_normal (B := A) (U := B)
  have hu : At (height (H ⧸ B)) ((H ⧸ A) ⧸ sectionGroup A B) :=
    (height.at_height (H ⧸ B)).equiv
      (QuotientGroup.quotientQuotientEquivQuotient _ _ h.strict.le).symm
  have hs := At.single_of_fits (sectionGroup A B) hu he
  apply lt_of_le_of_lt (height.le_iff.mpr (At.extension A (At.derived hd) hs))
  omega

theorem proper_nonalt
    (main : CFSG.Factors) (outer : OuterSolvable.{0})
    (ho : ¬ 5 ≤ letters T) (ht : ¬ TypeI T)
    (H : Subgroup (MulAut T)) (hm : ¬ inner T ≤ H) :
    height H < price T :=
  proper_nonalt_of_estimates main (OuterBudget.Estimates.of_solvable outer).at_floor ho ht H hm

end GI.Height

