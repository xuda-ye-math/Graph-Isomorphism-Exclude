module

public import GITheory.Abelian.Letters.Average

@[expose] public section

/-!
# Independence of different signed supports

A block may be unused, used in the initial orientation, or reversed.
The same two field-valued eigenvalues suffice in all characteristics.
-/

namespace GI.Abelian.Letters

open Module

variable {R : Type*} [Ring R]

inductive Sign
  | idle
  | plain
  | reverse
  deriving DecidableEq

def Marked (a : Rˣ) (x : R) : Sign → Prop
  | .idle => (a : R)^2 * x = x ∧ Commute (a : R) x
  | .plain => (∃ y, x = ((a : R)^2 - 1)*y) ∧ Commute (a : R) x
  | .reverse => (∃ y, x = ((a : R)^2 - 1)*y) ∧ (a : R) * x = x * (↑a⁻¹ : R)

variable (F : Type*) [Field F]

def spectrum (n : ℕ) : Sign → Bool → F
  | .idle, _ => n
  | .plain, false => 0
  | .plain, true => n
  | .reverse, _ => 0

theorem spectrum_injective {n : ℕ} (h : (n : F) ≠ 0) :
    Function.Injective (spectrum F n) := by
  intro i j he
  have he₀ := congrFun he false
  have he₁ := congrFun he true
  cases i <;> cases j <;> simp_all only [spectrum,ne_eq]

variable [Algebra F R]

theorem signed_eigenvalue {n : ℕ} {a : Rˣ} {x : R} {s : Sign}
    (ha : a^n = 1) (hs : Marked a x s) (b : Bool) :
    average F a n b x = spectrum F n s b • x := by
  cases s <;> cases b
  · exact average_fixed F a n x hs.1
  · exact average_plain F a n x hs.2
  · rw [average_moving F a n ha x hs.1,spectrum,zero_smul]
  · exact average_plain F a n x hs.2
  · rw [average_moving F a n ha x hs.1,spectrum,zero_smul]
  · rw [average_reverse F a n x hs.2,average_moving F a n ha x hs.1,spectrum,zero_smul]

theorem signed_bound [Module.Finite F R] {n : ℕ} {I J : Type*} [Fintype I]
    (hn : (n : F) ≠ 0) (a : J → Rˣ) (ha : ∀ j, a j ^ n = 1)
    (s : I → J → Sign) (hs : Function.Injective s)
    (v : I → R) (hv : ∀ i, v i ≠ 0) (he : ∀ i j, Marked (a j) (v i) (s i j)) :
    Fintype.card I ≤ finrank F R := by
  let T (z : J × Bool) := average F (a z.1) n z.2
  let f (i : I) (z : J × Bool) := spectrum F n (s i z.1) z.2
  have hf : Function.Injective f := by
    intro i j h
    apply hs
    funext k
    exact spectrum_injective F hn (funext fun b => congrFun h (k,b))
  exact (Vector.Affine.Slots.joint_independent T v f hv hf
    (fun i z => signed_eigenvalue F (ha z.1) (he i z.1) z.2)).fintype_card_le_finrank

end GI.Abelian.Letters
