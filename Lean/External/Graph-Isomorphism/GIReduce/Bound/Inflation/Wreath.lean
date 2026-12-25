module

public import GIReduce.Bound.Inflation.Recognize
public import GIReduce.Bound.Inflation.Diagonal

@[expose] public section

/-!
# One diagonal question for all positions of a perfect layer

The two sides of the current pair coset already agree on the upper
quotient. Apply the small permutation action in each base position,
retaining the permutation of positions. Equality of these image
wreath elements is then equivalent to agreement on the lower quotient.
-/

namespace GI.Faithful.Inflated

open GI.Faithful.Layer GI.Simple GI.Tables

variable {d k a N : ℕ} (t : TopQuestion d) {B U : Slice t.J} {w : PerfectStep B U}
    (D : w.Action a)

abbrev Target := Wreath D.act.range (Fin t.q)

def image : t.Source →* Target t D :=
  (Wreath.map (Fin t.q) D.act.rangeRestrict).comp (t.quotient B)

theorem image_iff {x y : t.Source} (h : t.quotient U x = t.quotient U y) :
    image t D x = image t D y ↔ t.quotient B x = t.quotient B y := by
  refine ⟨fun he => Wreath.ext (funext fun i => ?_) (show x.outer = y.outer from congrArg (fun z : Wreath U.cover.denote (Fin t.q) => z.outer) h),
    fun he => congrArg (Wreath.map (Fin t.q) D.act.rangeRestrict) he⟩
  apply w.separate D
  exact Prod.ext (congrFun (congrArg Wreath.base h) i)
    (congrArg Subtype.val (congrFun (congrArg Wreath.base he) i))

def number (N : ℕ) : Numbered (degree d N) (t.q + t.q * D.n) (Target t D) where
  action := Wreath.numbered t.q D.act.range.subtype
  injective := Wreath.numbered_injective _ _ D.act.range.subtype_injective
  gens := Wreath.generators t.q ((B.cover.generators.map B.cover.project).map D.act.rangeRestrict)
  generated := by
    apply Wreath.generators_spec
    rw [listGroup_map,B.cover.generators_project,
      Subgroup.map_top_of_surjective _ D.act.rangeRestrict_surjective]
  classBound := by
    have h : GammaHat d B.cover.denote := (B.enlarge w.above).classBound
    exact (Wreath.gammaHat (GammaHat.of_surjective _ D.act.rangeRestrict_surjective h)
      (by simpa using t.short)).increase (le d N)

theorem generators_length (N : ℕ) : (number t D N).gens.length ≤ t.measure^3 := by
  have h := t.relation_bound 1
  have he := t.degree_le
  have hi := t.min_measure
  rw [number,Wreath.generators_length,List.length_map,List.length_map]
  exact Size.mul (Size.one (show t.q ≤ t.measure by omega))
    (Size.add (by omega : 2 ≤ t.measure)
      (Size.one (show t.J.cover.generators.length ≤ t.measure by omega))
      (Size.one (show t.q ≤ t.measure by omega)))

def exponentNeeded (k a : ℕ) := 1 + (k + sparseExponent a 0) + 1

theorem ambient_bound (h : SmallIndex k N t) (he : t.J.cyclicLifts = []) :
    t.q + t.q * D.n ≤ (scale d N).P ^ exponentNeeded k a := by
  have hP := (scale d N).two_le_P
  have hq : t.q ≤ (scale d N).P :=
    t.short.trans ((le d N).trans ((Nat.le_add_right _ 2).trans (scale d N).degree_le_P))
  have hn := (D.degree he).trans (Size.mul
    (h.2.trans (Nat.pow_le_pow_left (index_base d N) _))
    (Nat.pow_le_pow_left (parameter d N) _))
  apply le_trans (Size.plus hP (Size.one hq) (Size.mul (Size.one hq) hn))
  apply Nat.pow_le_pow_right (by omega)
  unfold exponentNeeded
  omega

theorem test_bound (h : SmallIndex k N t) (he : t.J.cyclicLifts = [])
    (z : GeneratorCoset (t.Source × t.Source)) :
    (test (number t D N) (image t D) z).degree ≤ ceiling (degree d N) (exponentNeeded k a) := by
  rw [test_degree]
  exact Size.add (scale d N).two_le_P (ambient_bound t D h he) (ambient_bound t D h he)

end GI.Faithful.Inflated
