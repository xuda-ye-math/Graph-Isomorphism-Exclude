module

public import GITheory.Auxiliary.Radical.Lifts

@[expose] public section

/-!
# The affine equation and the next congruence

Sufficiency may require a pure translation. The corrected lift has
the same label and first residue as the original one.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable {G : Type*} [Group G]
variable {L : Layer F M}

namespace Lifts

variable (S : L.Lifts G)

variable (w : L.V) (t : L.Target) (a : G) (g : L.motions)

def hits (y : L.V) := L.act g (-w) + S.shift w a = y

def exact := ∃ g, S.valid a g ∧ t.next g

variable [Finite M] (hw : L.linear w = L.delta)

include hw in
theorem hits_iff (hg : S.valid a g) :
    S.hits w a g (t.moved w) ↔ t.accepts g := by
  rw [hits,S.at_lift w hw hg,t.shifted_iff]

include hw in
theorem necessary (hg : S.valid a g) (h : t.next g) : S.hits w a g (t.moved w) :=
  (S.hits_iff w t a g hw hg).mpr (t.necessary g h)

include hw in
theorem sufficient (hg : S.valid a g) (h : S.hits w a g (t.moved w)) :
    ∃ v, S.valid a v ∧ L.image v = L.image g ∧ t.next v := by
  have he := (S.hits_iff w t a g hw hg).mp h
  obtain ⟨r,hr,hr'⟩ := (L.hit_iff g t.value).mp he
  have hu := L.units hr
  let z := L.translation hr hu.1.unit hu.2.unit hu.1.unit_spec hu.2.unit_spec
  refine ⟨g*z.move,?_,by rw [map_mul,z.image,mul_one],?_⟩
  · simpa only [mul_one] using S.mul hg ((S.kernel _).mpr z.kernel)
  · exact (t.next_iff _).mpr (L.corrected _ _ hr' z)

include hw in
theorem exact_iff :
    S.exact t a ↔ ∃ g, S.valid a g ∧ S.hits w a g (t.moved w) := by
  constructor
  · rintro ⟨y,hy,he⟩
    exact ⟨y,hy,S.necessary w t _ _ hw hy he⟩
  · rintro ⟨y,hy,he⟩
    obtain ⟨v,hv,_,ht⟩ := S.sufficient w t _ _ hw hy he
    exact ⟨v,hv,ht⟩

include hw in
theorem hits_mul {h : L.motions} (hh : L.internal h) (y : L.V) :
    S.hits w a (g*h) (L.act h y) ↔ S.hits w a g y := by
  have ht := S.shift_mul w hw a ((S.kernel _).mpr hh)
  rw [mul_one,S.shift_one w hw,add_zero] at ht
  have hi : Function.Injective (L.act h) := by
    apply Function.LeftInverse.injective (g := L.act h⁻¹)
    intro x
    rw [← act_mul,mul_inv_cancel,act_one]
  unfold hits
  conv_lhs => rw [L.act_mul,ht,← map_add]
  exact hi.eq_iff

end Lifts

end Layer

end GI.Auxiliary.Radical
