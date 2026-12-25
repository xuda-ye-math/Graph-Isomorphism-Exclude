module

public import GIMachine.Quartic.Field.Product

@[expose] public section

/-!
# Ordinary matrix multiplication over a prime field

For the ordered list of all finite indices, list contraction agrees with
the usual matrix product. The result includes rectangular and empty
matrices, without any assumptions on the entries.
-/

namespace GI.RAM.Quartic.Coeff

open Formula

section

variable {p m n k : ℕ}

theorem inner_fin (v w : Fin n → ZMod p) :
    inner (List.finRange n) v w = dotProduct v w := by
  unfold inner dotProduct
  apply Fintype.sum_equiv (finCongr List.length_finRange)
  intro j
  have h : (List.finRange n).get j = finCongr List.length_finRange j := by
    rw [List.get_eq_getElem, List.getElem_finRange]
    rfl
  rw [h]

theorem mv_fin (A : Matrix (Fin m) (Fin n) (ZMod p)) (v : Fin n → ZMod p) :
    mv (List.finRange n) A v = Matrix.mulVec A v :=
  funext fun i => inner_fin (A i) v

theorem vm_fin (v : Fin n → ZMod p) (B : Matrix (Fin n) (Fin k) (ZMod p)) :
    vm (List.finRange n) v B = Matrix.vecMul v B :=
  funext fun j => inner_fin v (fun i => B i j)

theorem mm_fin (A : Matrix (Fin m) (Fin n) (ZMod p)) (B : Matrix (Fin n) (Fin k) (ZMod p)) :
    mm (List.finRange n) A B = A * B :=
  funext fun i => funext fun j => inner_fin (A i) (fun t => B t j)

end

def finVector {p n : ℕ} (v : Fin n → ZMod p) := vector (List.finRange n) v

def finMatrix {p m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod p)) :=
  matrix (List.finRange m) (List.finRange n) A

variable {α : Type} {Γ : Context α} {p m n k : α → ℕ}
    {A : ∀ a, Matrix (Fin (m a)) (Fin (n a)) (ZMod (p a))}
    {B : ∀ a, Matrix (Fin (n a)) (Fin (k a)) (ZMod (p a))}
    {v : ∀ a, Fin (n a) → ZMod (p a)}

theorem fin_rows (hA : Word Γ (fun a => finMatrix (A a))) : Num Γ m := by
  unfold finMatrix at hA
  exact (rows hA).congr fun _ => List.length_finRange

theorem fin_width (hv : Word Γ (fun a => finVector (v a))) : Num Γ n := by
  unfold finVector at hv
  exact (width hv).congr fun _ => List.length_finRange

theorem fin_length (hn : Num Γ n) : Num Γ (fun a => (List.finRange (n a)).length) :=
  hn.congr fun _ => List.length_finRange.symm

variable [∀ a, Fact (p a).Prime]

theorem matrix_mul (hp : Num Γ p) (hk : Num Γ k)
    (hA : Word Γ (fun a => finMatrix (A a))) (hB : Word Γ (fun a => finMatrix (B a))) :
    Word Γ (fun a => finMatrix (A a * B a)) := by
  unfold finMatrix at hA hB ⊢
  apply (mul_matrix hp (rows hB) (fin_length hk) hA hB).congr
  intro a
  rw [mm_fin]

theorem matrix_mulVec (hp : Num Γ p)
    (hA : Word Γ (fun a => finMatrix (A a))) (hv : Word Γ (fun a => finVector (v a))) :
    Word Γ (fun a => finVector (Matrix.mulVec (A a) (v a))) := by
  unfold finMatrix at hA
  unfold finVector at hv ⊢
  apply (mul_vector hp hA hv).congr
  intro a
  rw [mv_fin]

theorem matrix_vecMul (hp : Num Γ p) (hk : Num Γ k)
    (hv : Word Γ (fun a => finVector (v a))) (hB : Word Γ (fun a => finMatrix (B a))) :
    Word Γ (fun a => finVector (Matrix.vecMul (v a) (B a))) := by
  unfold finMatrix at hB
  unfold finVector at hv ⊢
  apply (vector_mul hp (fin_length hk) hv hB).congr
  intro a
  rw [vm_fin]

end GI.RAM.Quartic.Coeff
