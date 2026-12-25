module

public import GIReduce.Table.Fixed.Joint.Numbered
public import GIReduce.Table.Fixed.Joint.Natural

@[expose] public section

/-!
# The two options for simple coordinates of a nonabelian chief step

Number a single factor whenever its order is below the cutoff. Above
the cutoff the presentation hypothesis forces a natural alternating
group. Existence of either kind of coordinates is independent of any
algorithm for finding them.
-/

namespace GI.Tables.Fixed.Joint

open GI.Simple GI.ChiefStep

variable {H T : Type} [Group H] [Group T] {s d N k a b : ℕ} {x : Section d s H}

inductive Coordinates (x : Section d s H) (a b : ℕ) : Type 1 where
  | numbered (z : NumberedFactor x) (small : z.size ≤ (Scales.mk d).P ^ sparseExponent a b)
  | letters (z : LettersFactor x)

namespace Coordinates

variable (hd : 5 ≤ d) (hw : x.Wide N k) (bound : SmallPresentations.{0} d (Scales.mk d).P a b)

def labels : Coordinates x a b → x.Labels
  | .numbered z h => z.labels bound h
  | .letters z => z.labels hd hw

theorem shape (z : Coordinates x a b) (hn : 16 ≤ N) (ht : x.n ≤ N ^ 4)
    (hs : Factor.ShortPower x.B x.U N) :
    Shape (z.labels hd hw bound) N (sparseExponent a b + 1) := by
  cases z with
  | numbered z h => exact z.shape bound h hn hs
  | letters z => exact z.shape hd hw hn ht hs (by omega)

include bound in
theorem large_alternating [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    {m : ℕ} (hm : 1 ≤ m) (e : sectionGroup x.B x.U ≃* (Fin m → T))
    (h : (Scales.mk d).P ^ sparseExponent a b < Nat.card T) : NaturalAlternating T :=
  by_contra fun ho => (bound.sparse (x.embeds e hm) ho).1.not_gt h

include bound in
theorem exists_for (x : Section d s H) : Nonempty (Coordinates x a b) := by
  have : Finite H := Finite.of_injective x.base.action x.base.injective
  obtain ⟨S,_,_,_,_,ι,_,_,⟨e⟩⟩ := x.factor.chief.section_minimal.power x.nonabelian
  let f := e.trans (MulEquiv.arrowCongr (Finite.equivFin ι) (MulEquiv.refl S))
  by_cases h : Nat.card S ≤ (Scales.mk d).P ^ sparseExponent a b
  · exact ⟨.numbered {
      T := S
      count := Nat.card ι
      positive := Nat.card_pos
      coordinates := f
      size := Nat.card S
      number := Finite.equivFin S } h⟩
  obtain ⟨v,hv,⟨w⟩⟩ := large_alternating (x := x) bound Nat.card_pos f (Nat.lt_of_not_ge h)
  exact ⟨.letters ⟨Nat.card ι,Nat.card_pos,v,hv,e.trans (MulEquiv.arrowCongr (Finite.equivFin ι) w)⟩⟩

end Coordinates

end GI.Tables.Fixed.Joint
