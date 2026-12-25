module

public import GIE.Transport.Representation
public import GITheory.Algebra.Finite.LinearAction

@[expose] public section

/-!
# Small linear transport for one doubling

The acting group may have a kernel on the positions. Source and target
are evaluated in the same chart. The old representative w occurs on
the right of each surviving element, so the target query uses w⁻¹.
-/

noncomputable section

namespace GIE.Transport

open Equiv Matrix GI.FiniteAlgebra
open scoped Kronecker

variable {I G J K : Type*} [Field K] [Group G] [Fintype J] [DecidableEq J]

abbrev Tensors (K J : Type*) := Matrix (J × J) (J × J) K

def liftMatrix (D : Matrix J J K) : Tensors K J →ₗ[K] Tensors K J where
  toFun M := (D ⊗ₖ D)ᵀ * M * (D ⊗ₖ D)
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' a M := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

theorem liftMatrix_one (X : Tensors K J) : liftMatrix 1 X = X := by
  change (_ ⊗ₖ _)ᵀ * X * (_ ⊗ₖ _) = X
  rw [one_kronecker_one,transpose_one,Matrix.one_mul,Matrix.mul_one]

omit [DecidableEq J] in
theorem liftMatrix_mul (D E : Matrix J J K) (X : Tensors K J) :
    liftMatrix (D*E) X = liftMatrix E (liftMatrix D X) := by
  change ((D*E) ⊗ₖ (D*E))ᵀ * X * ((D*E) ⊗ₖ (D*E)) =
    (E ⊗ₖ E)ᵀ * ((D ⊗ₖ D)ᵀ * X * (D ⊗ₖ D)) * (E ⊗ₖ E)
  rw [mul_kronecker_mul,transpose_mul]
  simp only [Matrix.mul_assoc]

variable [DecidableEq I] {A B : Family I} {i : ℕ} {l : List I}
  {ρ : G →* Perm I} {w : Perm I}

structure Round (K : Type*) [Field K] (A B : Family I) (l : List I)
    (i : ℕ) (ρ : G →* Perm I) (w : Perm I) : Prop where
  full : ∀ x, x ∈ l
  source : passes K A l i
  target : passes K B l i
  fixes : ∀ g, Agree K (move A (ρ g)) A (2*2^i)
  old : Agree K (move A w) B (2*2^i)

namespace Round

abbrev Index (K : Type*) [Field K] (A : Family I) (l : List I) (i : ℕ) :=
  Fin (compact K A l i).length

def linear (H : Round K A B l i ρ w) :
    LinearRight K G (Tensors K (Index K A l i)) where
  act g := liftMatrix (action K A (compact K A l i).get (ρ g))
  act_one X := by rw [map_one,(chart H.full H.source).one,liftMatrix_one]
  act_mul g t X := by
    rw [map_mul,(chart H.full H.source).mul (level_names l H.full i)
      ((compact_test K A l i).mpr H.source) _ _ (H.fixes g),liftMatrix_mul]

def vector (K : Type*) [Field K] (A : Family I) (l : List I) (i : ℕ) :=
  fourth (evaluate K A (compact K A l i))

def goal (K : Type*) [Field K] (A B : Family I) (l : List I) (i : ℕ) (w : Perm I) :=
  fourth (rows K B (shifted w⁻¹ (compact K A l i).get))

theorem acts (H : Round K A B l i ρ w) (g : G) :
    H.linear.act g (vector K A l i) =
      fourth (evaluate K (move A (ρ g)) (compact K A l i)) := by
  let f := (compact K A l i).get
  change liftMatrix (action K A f (ρ g)) (fourth (rows K A f)) =
    fourth (rows K (move A (ρ g)) f)
  rw [moved_fourth,← (chart H.full H.source).correct,fourth_mul]
  rfl

theorem exact (H : Round K A B l i ρ w) (g : G) :
    H.linear.act g (vector K A l i) = goal K A B l i w ↔
    Agree K (move A (ρ g * w)) B (2*2^(i+1)) := by
  have old := (Agree.undo w).mp H.old
  have back : Agree K (move B w⁻¹) A (2*2^i) := fun s hs => (old s hs).symm
  rw [H.acts,goal,← moved_fourth,move_mul,Agree.undo w,pow_succ']
  exact advance H.full (passes_move H.full H.source _) (passes_move H.full H.target _)
    (H.fixes g) back

theorem dimension :
    Fintype.card ((Index K A l i × Index K A l i) × (Index K A l i × Index K A l i)) ≤
      A.card^4 := by
  simp only [Index,Fintype.card_prod,Fintype.card_fin]
  simpa only [show (4 : ℕ) = 2+2 by rfl,pow_add,pow_two] using
    Nat.pow_le_pow_left (compact_size K A l i) 4

end Round

end GIE.Transport
