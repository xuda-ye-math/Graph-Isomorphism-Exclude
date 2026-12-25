module

public import GITheory.Auxiliary.SingleExponential.Central.Slices

@[expose] public section

/-!
# Projection, internal operators and the insertion arrow

These equalities reduce all equations on a direct sum to matrix equations
on the indicated blocks. The internal operators are repeated at every
label, and the insertion targets one distinguished copy.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Slices

open Matrix Equiv

variable {F I J P Q : Type} [Field F]


def join (S : Matrix P P F) (V : Matrix Q Q F) : Matrix (P ⊕ Q) (P ⊕ Q) F :=
  Matrix.fromBlocks S 0 0 V

def send (M : Matrix P Q F) : Matrix (P ⊕ Q) (P ⊕ Q) F := Matrix.fromBlocks 0 M 0 0

section

variable [Fintype P] [Fintype Q] (S : Matrix P P F) (V : Matrix Q Q F)

theorem project [DecidableEq P] (W : Matrix (P ⊕ Q) (P ⊕ Q) F) :
    join 1 0 * W = W * join 1 0 ↔ ∃ S V, W = join S V := by
  constructor
  · intro h
    refine ⟨W.toBlocks₁₁,W.toBlocks₂₂,?_⟩
    rw [← fromBlocks_toBlocks W] at h
    simp [join,Matrix.fromBlocks_multiply] at h
    exact (fromBlocks_toBlocks W).symm.trans (by rw [h.1,← h.2]; rfl)
  rintro ⟨S,V,rfl⟩
  simp [join,Matrix.fromBlocks_multiply]

theorem parallel (L L' : Matrix P P F) (R R' : Matrix Q Q F) :
    join L R * join S V = join S V * join L' R' ↔ L * S = S * L' ∧ R * V = V * R' := by
  simp [join,Matrix.fromBlocks_multiply]

theorem vertical (M : Matrix P Q F) :
    send M * join S V = join S V * send M ↔ M * V = S * M := by
  simp [join,send,Matrix.fromBlocks_multiply]

end

variable [DecidableEq I] [DecidableEq J]

def internal (I : Type) [DecidableEq I] (A : J → J → Matrix Q Q F) :=
  table fun i j : I × J => if i.1 = j.1 then A i.2 j.2 else 0

def target (I : Type) [DecidableEq I] (j : J) (A : Matrix Q Q F) :=
  internal I (fun a b => if a = j ∧ b = j then A else 0)

def attach (I : Type) [DecidableEq I] (j : J) (A : Matrix P Q F) :=
  table fun i (v : I × J) => if v = (i,j) then A else 0

variable [Fintype I] [Fintype J] [Fintype Q] (e : Perm I) (f : I → Perm J)
    (u : Perm (I × J)) (hu : ∀ i j, u (i,j) = (e i,f i j)) (V : I × J → Matrix Q Q F)

include hu

theorem within (A : J → J → Matrix Q Q F) :
    internal I A * moving u V = moving u V * internal I A ↔
      ∀ i a b, A a b * V (i,b) = V (i,a) * A (f i a) (f i b) := by
  rw [internal,relation]
  constructor
  · intro h i a b
    simpa [hu] using h (i,a) (i,b)
  rintro h ⟨i,a⟩ ⟨j,b⟩
  by_cases he : i = j
  · subst j
    simpa [hu] using h i a b
  simp [hu,he]

variable (j : J) (hj : ∀ i, f i j = j)

include hj

theorem ending (A : Matrix Q Q F) :
    target I j A * moving u V = moving u V * target I j A ↔
      ∀ i, A * V (i,j) = V (i,j) * A := by
  rw [target,within e f u hu]
  constructor
  · intro h i
    simpa [hj] using h i j j
  intro h i a b
  simp only [show (f i a = j ∧ f i b = j) = (a = j ∧ b = j) by
    rw [← hj i,Equiv.apply_eq_iff_eq,Equiv.apply_eq_iff_eq,hj]]
  split
  · next he => rw [he.1,he.2,h]
  simp

theorem link [Fintype P] (S : I → Matrix P P F) (A : Matrix P Q F) :
    attach I j A * moving u V = moving e S * attach I j A ↔
      ∀ i, A * V (i,j) = S i * A := by
  rw [attach,relation]
  constructor
  · intro h i
    simpa [hu,hj] using h i (i,j)
  intro h i v
  simp only [show (u v = (e i,j)) = (v = (i,j)) by
    rw [← show u (i,j) = (e i,j) by rw [hu,hj],u.apply_eq_iff_eq]]
  split
  · next he => rw [he,h]
  simp

end GI.Auxiliary.SingleExponential.Central.Slices
