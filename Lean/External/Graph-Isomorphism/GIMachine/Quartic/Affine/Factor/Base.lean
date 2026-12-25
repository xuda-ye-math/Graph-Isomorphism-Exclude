module

public import GIMachine.Quartic.Affine.Nonunit.Find
public import GIMachine.First.Atom.Strip.Iterate
public import GIReduce.Algebra.Finite.Roots

@[expose] public section

/-!
# Polynomial words over an extension field

A polynomial is its list of coefficients in ascending order, ending
at its natural degree. This convention includes one row for zero.
A bounded coefficient formula determines the exact length by a scan
from the highest possible index down to the constant term.
-/

noncomputable section

namespace GI.RAM.Quartic.Factor

open Module Polynomial GI.FiniteAlgebra Formula Elimination Nonunit First.Image

variable {α : Type} {Γ : Context α} {p e : α → ℕ} [∀ a, Fact (p a).Prime]
    {L : α → Type} [∀ a, Field (L a)] [∀ a, Algebra (ZMod (p a)) (L a)]
    {b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)}
    {f g : ∀ a, (L a)[X]} {x : ∀ a, L a} {n : α → ℕ}

section Encoding

variable {q k : ℕ} [Fact q.Prime] {K : Type} [Field K] [Algebra (ZMod q) K]

def code (B : Basis (Fin k) (ZMod q) K) (P : K[X]) :=
  rows (Coordinates.fromBasis B).tests ((List.range (P.natDegree + 1)).map P.coeff)

theorem code_length (B : Basis (Fin k) (ZMod q) K) (P : K[X]) {m : ℕ}
    (hm : P.natDegree ≤ m) : (code B P).length ≤ capacity q (m+1) k := by
  apply (rows_length _ _).trans
  rw [List.length_map,List.length_range,Coordinates.fromBasis,List.length_map,List.length_finRange]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right hm _) _)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hm _))

end Encoding

def Written (Γ : Context α) (b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a))
    (f : ∀ a, (L a)[X]) : Prop := Word Γ (fun a => code (b a) (f a))

def Coefficients (Γ : Context α) (b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a))
    (f : ∀ a, (L a)[X]) : Prop :=
  ∀ {β : Type} {Δ : Context β} {π : β → α}, Inclusion Γ Δ π → ∀ {j : β → ℕ}, Num Δ j →
    Word Δ (fun z => row (Coordinates.fromBasis (b (π z))).tests ((f (π z)).coeff (j z)))

namespace Written

theorem word (h : Written Γ b f) : Word Γ (fun a => code (b a) (f a)) := h

theorem congr (h : Written Γ b f) (he : ∀ a, f a = g a) : Written Γ b g := funext he ▸ h

theorem weaken (h : Written Γ b f) {β : Type} {Δ : Context β} {π : β → α}
    (i : Inclusion Γ Δ π) : Written Δ (fun z => b (π z)) (fun z => f (π z)) :=
  h.word.weaken i

theorem reindex (h : Written Γ b f) {β : Type} (π : β → α) :
    Written (Γ.reindex π) (fun z => b (π z)) (fun z => f (π z)) :=
  h.word.reindex π

theorem liftFin (h : Written Γ b f) (k : α → ℕ) :
    Written (Γ.bindFin k) (fun z => b z.1) (fun z => f z.1) :=
  h.word.liftFin k

theorem degree (h : Written Γ b f) : Num Γ (fun a => (f a).natDegree) := by
  have hlen := count (xs := fun a => (List.range ((f a).natDegree + 1)).map (f a).coeff)
    (cs := fun a => (Coordinates.fromBasis (b a)).tests) h.word
  exact (hlen.sub (Num.const _ 1)).congr fun _ => by simp

theorem coeff (h : Written Γ b f) (v : Visible Γ b) (hn : Num Γ n) :
    Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests ((f a).coeff (n a))) := by
  let xs := fun a => (List.range ((f a).natDegree + 1)).map (f a).coeff
  let i : ∀ a, Fin (xs a).length := fun a => ⟨min (n a) (f a).natDegree,by
    simp only [xs,List.length_map,List.length_range]
    exact Nat.lt_succ_of_le (min_le_right ..)⟩
  have hi : Num Γ (fun a => (i a).val) :=
    (hn.iteLe h.degree hn h.degree).congr fun _ => (min_def ..).symm
  have hw := row_at (cs := fun a => (Coordinates.fromBasis (b a)).tests)
    (xs := xs) (i := i) v.width h.word hi
  apply (Word.iteLe hn h.degree hw v.zero).congr
  intro a
  split
  · rename_i ha
    simp only [xs,i,List.get_eq_getElem,List.getElem_map,List.getElem_range,min_eq_left ha]
  · rename_i ha
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge ha)]

theorem leading (h : Written Γ b f) (v : Visible Γ b) :
    Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (f a).leadingCoeff) :=
  h.coeff v h.degree

theorem test_zero (h : Written Γ b f) (v : Visible Γ b) :
    Num Γ (fun a => bit (f a = 0)) :=
  (is_zero _ _ (h.leading v)).congr fun _ => by rw [leadingCoeff_eq_zero]

theorem of_degree (hd : Num Γ (fun a => (f a).natDegree)) (hc : Coefficients Γ b f) :
    Written Γ b f := by
  let xs := fun a => List.range ((f a).natDegree + 1)
  let k := fun a => (xs a).length
  have hk : Num Γ k := (hd.add (Num.const _ 1)).congr fun _ => List.length_range.symm
  refine map_rows (I := fun _ => ℕ) (l := xs) (cs := fun a => (Coordinates.fromBasis (b a)).tests)
    (fun a => (f a).coeff) hk ?_
  apply hc (π := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  exact (Num.finIndex Γ k).congr fun _ => by simp only [xs,List.get_eq_getElem,List.getElem_range]

theorem of_bound (hn : Num Γ n) (hb : ∀ a, (f a).natDegree ≤ n a)
    (hc : Coefficients Γ b f) : Written Γ b f := by
  let k := fun a => n a + 1
  let j := fun z : Σ a, Fin (k a) => n z.1 - z.2.val
  let good := fun a (i : Fin (k a)) =>
    n a - i.val = 0 ∨ (f a).coeff (n a - i.val) ≠ 0
  have hj : Num (Γ.bindFin k) j := (hn.liftFin k).sub (Num.finIndex Γ k)
  have hz := is_zero _ _ (hc (π := Sigma.fst) ⟨some,fun _ _ => rfl⟩ hj)
  have ht : Num (Γ.bindFin k) (fun z => bit (good z.1 z.2)) := by
    apply (bit_not (bit_and (bit_not (bit_isZero hj)) hz)).congr
    intro z
    simp only [good,j,not_and_or,not_not,ne_eq]
  let i : ∀ a, Fin (k a) := fun a => ⟨n a - (f a).natDegree,
    Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  have hidx : ∀ a, n a - (i a).val = (f a).natDegree :=
    fun a => Nat.sub_sub_self (hb a)
  have hi : Num Γ (fun a => (i a).val) := by
    refine firstFin (hn.add (Num.const _ 1)) (p := good) ht i ?_ ?_
    · intro a
      unfold good
      rw [hidx]
      by_cases h : f a = 0
      · exact Or.inl (by rw [h,natDegree_zero])
      exact Or.inr (leadingCoeff_ne_zero.mpr h)
    intro a u hu
    have lt : (f a).natDegree < n a - u.val := by
      change u.val < n a - (f a).natDegree at hu
      omega
    exact fun h => h.elim (fun he => (Nat.ne_of_gt ((Nat.zero_le _).trans_lt lt)) he)
      (fun he => he (coeff_eq_zero_of_natDegree_lt lt))
  exact of_degree ((hn.sub hi).congr hidx) hc

end Written
end GI.RAM.Quartic.Factor
