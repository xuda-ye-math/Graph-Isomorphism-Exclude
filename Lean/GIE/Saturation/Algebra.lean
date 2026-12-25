module

public import GIE.Saturation.Stable

@[expose] public section

/-! # A coherent configuration that also records every singleton closure -/

noncomputable section
namespace GIE.Saturation

open GI GI.RAM.First.Image GIE.Pieces GIE.Boundary GIE.Closure Equiv

variable {n t : ℕ} {A B : Cut n} {x y z u v : Fin n} {p : Maps n}

variable {c : Palette n}

/-- This interface uses only equality of colors. In particular, it does not
prescribe an algorithm for choosing a diagonal class. -/
structure Coherent (A : Cut n) (t : ℕ) (c : Palette n) : Prop where
  swap : ∀ {x y u v}, c x y = c u v → c y x = c v u
  start : ∀ {x y u v}, c x y = c u v → dial c x = dial c u
  same : ∀ {x y u v}, c x y = c u v → (x = y ↔ u = v)
  edge : ∀ {x y u v}, c x y = c u v → (A.edge x y ↔ A.edge u v)
  core : ∀ {x y u v}, c x y = c u v → (A.core x ↔ A.core u)
  rest : ∀ {x y u v}, c x y = c u v → (A.rest x ↔ A.rest u)
  close : ∀ {x y u v}, c x y = c u v → (reach A t c x y ↔ reach A t c u v)
  links : ∀ {x y u v}, c x y = c u v → ∃ e : Maps n,
    ∀ z, c x z = c u (e z) ∧ c z y = c (e z) v

def Uniform (A : Cut n) (t : ℕ) (c : Palette n) :=
  ∀ ⦃x y u v⦄, c x y = c u v → ∀ i, i < span n → key A t c x y i = key A t c u v i

theorem uniform (A : Cut n) (t : ℕ) : Uniform A t (stable A t) := by
  intro x y u v h i l
  have s : next A t (stable A t) x y = next A t (stable A t) u v := by rw [exact,h]
  have w : profile A t (stable A t) (x,y) = profile A t (stable A t) (u,v) := rank_eq.mp s
  exact congrFun (congrArg ofLex w) ⟨i,l⟩

theorem Uniform.freq (h : Uniform A t c) (e : c x y = c u v) {a b : ℕ}
    (l : a < width n) (r : b < width n) : freq c x y a b = freq c u v a b := by
  let i := 9 + (b + width n * a)
  have d : i < span n := by
    apply Nat.add_lt_add_left
    have m := Nat.mul_le_mul_left (width n) l
    rw [Nat.mul_succ] at m
    omega
  have z := h e i d
  have h9 : 9 ≤ i := Nat.le_add_right ..
  have q : (i-9) / width n = a := by
    simp [i,Nat.add_mul_div_left _ _ (by omega : 0 < width n),Nat.div_eq_of_lt r]
  have w : (i-9) % width n = b := by simp [i,Nat.mod_eq_of_lt r]
  simpa only [key,ite_eq_right (show i ≠ 0 by omega),ite_eq_right (show i ≠ 1 by omega),
    ite_eq_right (show i ≠ 2 by omega),ite_eq_right (show i ≠ 3 by omega),
    ite_eq_right (show i ≠ 4 by omega),ite_eq_right (show i ≠ 5 by omega),
    ite_eq_right (show i ≠ 6 by omega),ite_eq_right (show i ≠ 7 by omega),
    ite_eq_right (show i ≠ 8 by omega),q,w] using z

theorem bit_same {P Q : Prop} (h : bit P = bit Q) : P ↔ Q := by rw [← bit_eq P,h,bit_eq]

theorem Uniform.coherent (h : Uniform A t c) (q : bounded c) : Coherent A t c := by
  have l := positive (n := n)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro _ _ _ _ e
    exact h e 1 (by omega)
  · intro _ _ _ _ e
    exact h e 2 (by omega)
  · intro _ _ _ _ e
    exact bit_same (h e 4 (by omega))
  · intro _ _ _ _ e
    exact bit_same (h e 5 (by omega))
  · intro _ _ _ _ e
    exact bit_same (h e 6 (by omega))
  · intro _ _ _ _ e
    exact bit_same (h e 7 (by omega))
  · intro _ _ _ _ e
    exact bit_same (h e 8 (by omega))
  · intro x y u v e
    have w : Aligned (fun z => (c x z,c z y)) (fun z => (c u z,c z v)) := by
      apply scan.mpr
      rintro ⟨a,b⟩ p
      have s : a < width n ∧ b < width n := by
        rcases p with ⟨z,w⟩ | ⟨z,w⟩ <;> cases w <;> exact ⟨q _ _,q _ _⟩
      simp only [Prod.mk.injEq]
      exact h.freq e s.1 s.2
    obtain ⟨g,g'⟩ := w
    exact ⟨g,fun z => Prod.mk.inj (g' z)⟩

theorem coherent (A : Cut n) (t : ℕ) : Coherent A t (stable A t) :=
  (uniform A t).coherent (bound A t)

end GIE.Saturation
