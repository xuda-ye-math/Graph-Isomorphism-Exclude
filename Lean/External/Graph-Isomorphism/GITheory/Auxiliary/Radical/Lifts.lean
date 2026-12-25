module

public import GITheory.Auxiliary.Radical.Goal

@[expose] public section

/-!
# Lifts of permutation labels at a fixed layer

Only the section on labels is stored. Neither that section nor any
later choice of representatives has to respect multiplication.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable (L : Layer F M)

structure Lifts (G : Type*) [Group G] where
  valid : G → L.motions → Prop
  mul : ∀ {a b g h}, valid a g → valid b h → valid (a*b) (g*h)
  inv : ∀ {a g}, valid a g → valid a⁻¹ g⁻¹
  kernel : ∀ g, valid 1 g ↔ L.internal g
  choose : G → L.motions
  full : ∀ a, valid a (choose a)

variable {G : Type*} [Group G]
variable {L}

namespace Lifts

variable (S : L.Lifts G) {a b : G} {g h : L.motions}

theorem one : S.valid 1 1 := (S.kernel _).mpr ⟨L.first.one_mem,L.second.one_mem⟩

theorem difference (hg : S.valid a g) (hh : S.valid a h) : L.internal (g*h⁻¹) := by
  have ht := S.mul hg (S.inv hh)
  rwa [mul_inv_cancel,S.kernel] at ht

theorem act_of_image (eq : L.image g = L.image h) (x : L.V) :
    L.act g x = L.act h x := by
  have e := L.trivial_act (g*h⁻¹) (by rw [map_mul,map_inv,eq,mul_inv_cancel]) x
  have he := congrArg (L.act h) e
  rwa [← L.act_mul,inv_mul_cancel_right] at he

variable (w : L.V)

def shift (a : G) := L.shifted (S.choose a) w

variable [Finite M] (hw : L.linear w = L.delta)

include hw

theorem independent (hg : S.valid a g) (hh : S.valid a h) :
    L.shifted g w = L.shifted h w := by
  have ht := L.internal_zero _ (S.difference hg hh) hw
  have he := L.shifted_mul (g*h⁻¹) h w
  rwa [inv_mul_cancel_right,ht,map_zero,zero_add] at he

theorem at_lift (hg : S.valid a g) : S.shift w a = L.shifted g w :=
  S.independent w hw (S.full a) hg

theorem shift_one : S.shift w 1 = 0 :=
  (S.at_lift w hw S.one).trans (L.shifted_one w)

theorem shift_mul (a : G) (hb : S.valid b h) :
    S.shift w (a*b) = L.act h (S.shift w a) + S.shift w b := by
  rw [S.at_lift w hw (S.mul (S.full a) hb),L.shifted_mul,S.at_lift w hw hb]
  rfl

omit [Finite M] in
theorem central (s : L.Section) (a : G) : s.actions.central (S.shift w a) := by
  intro c
  obtain ⟨r,rfl⟩ := L.onto c
  rw [s.left_read,s.post_read]
  exact sub_eq_zero.mp (L.central _ hw _)

end Lifts

end Layer

end GI.Auxiliary.Radical
