module

public import GIMachine.Quartic.Affine.Radical.Series
public import GIMachine.Quartic.Affine.Radical.Sweep
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# A uniform determinant coefficient formula

After the last sweep the matrix is upper triangular modulo the
requested power of X. The diagonal product can be formed in a
fixed-width coefficient array. No inverses or integer divisions
by the degree occur.
-/

noncomputable section

namespace GI.RAM.Quartic.Affine.Radical

open Formula Polynomial

section Products

variable {n : ℕ} {R : Type} [CommRing R] (A : Square n R)

def diagonalProduct (j : ℕ) :=
  (((List.finRange n).map (fun i => A i i)).take j).prod

theorem diagonal_zero : diagonalProduct A 0 = 1 := by simp [diagonalProduct]

theorem diagonal_succ (i : Fin n) :
    diagonalProduct A (i.val+1) = diagonalProduct A i.val * A i i := by
  have h : i.val < ((List.finRange n).map fun i => A i i).length := by simp
  rw [diagonalProduct, List.prod_take_succ _ i.val h, List.getElem_map, List.getElem_finRange]
  rfl

theorem diagonal_end : diagonalProduct A n = ∏ i, A i i := by
  rw [diagonalProduct, Fin.prod_univ_def, List.take_of_length_le (by simp)]

end Products

variable {α : Type} {Γ : Context α} {p n m k : α → ℕ}
    {P : ∀ a, Square (n a) (ZMod (p a))[X]}
    {A : ∀ a, Square (n a) (ZMod (p a))}

theorem diagonal_series (hn : Num Γ n) (hm : Num Γ m)
    (h : Word Γ (fun a => stack (m a) (P a))) (i : ∀ a, Fin (n a))
    (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => series (m a) (P a (i a) (i a))) := by
  apply series_word hm
  have hh := stack_at (h.liftFin m) (Num.finIndex Γ m) (fun z => z.2.isLt)
  exact entry (hn.liftFin m) hh (fun z => i z.1) (fun z => i z.1) (hi.liftFin m) (hi.liftFin m)

variable [∀ a, Fact (p a).Prime]

theorem product_word (hp : Num Γ p) (hn : Num Γ n) (hm : Num Γ m)
    (h : Word Γ (fun a => stack (m a) (P a))) :
    Word Γ (fun a => series (m a) (∏ i, P a i i)) := by
  let v := fun a j => series (m a) (diagonalProduct (P a) j)
  let Δ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)
  have first : Word Γ (fun a => v a 0) :=
    (series_one hp hm).congr fun a => by simp only [v, diagonal_zero]
  have hd : Num Δ (fun z => n z.1) := hn.pull Sigma.fst (fun t => some (some t)) (fun _ _ => rfl)
  have hl : Num Δ (fun z => p z.1) := hp.pull Sigma.fst (fun t => some (some t)) (fun _ _ => rfl)
  have hw : Num Δ (fun z => m z.1) := hm.pull Sigma.fst (fun t => some (some t)) (fun _ _ => rfl)
  have hi : Num Δ (fun z => z.2.val) := (Num.finIndex Γ n).pull id some (fun _ _ => rfl)
  have mat : Word Δ (fun z => stack (m z.1) (P z.1)) :=
    h.pull Sigma.fst (fun t => some (some t)) (fun _ _ => rfl)
  have old : Word Δ (fun z => series (m z.1) (diagonalProduct (P z.1) z.2.val)) :=
    Word.input Δ none
  have step : Word Δ (fun z => v z.1 (z.2.val+1)) := by
    apply (series_mul hl hw old (diagonal_series hd hw mat Sigma.snd hi)).congr
    intro z
    simp only [v, diagonal_succ]
  have cap := (hm.add (Num.const Γ 1)).add (hm.mul hp)
  apply (Word.iterateFin (v := v) first hn step cap (fun _ _ _ => series_bound _ _)).congr
  intro a
  simp only [v, diagonal_end]

theorem determinant (hp : Num Γ p) (hn : Num Γ n) (hk : Num Γ k)
    (h : Word Γ (fun a => Coeff.finMatrix (A a))) :
    Coeff Γ (fun a => (pencil (A a)).det.coeff (k a)) := by
  have hd := product_word hp hn (hk.add (Num.const Γ 1)) (triangle_word hp hn hk h)
  exact (series_at hd hk (fun _ => Nat.lt_succ_self _)).congr fun a => diagonal (A a) (k a)

end GI.RAM.Quartic.Affine.Radical
