module

public import GIReduce.LogSquared.Tables.LinearComplete

@[expose] public section

/-!
# Keeping the supported special linear group in a descent

A split injection records both the active space and the complementary
fixed space. Neither is required to consist of standard coordinates.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}

open GI.LogSquared.Models GI.Height.OuterBudget.Projective
variable {m : ℕ}

open GI.LogSquared.Dense
variable {l k : ℕ}

def extend (P : Block F m k) (X : Rect F k k) := 1 + P.put * (X - 1) * P.get

def Supports (H : Subgroup SL(m,F)) (P : Block F m k) : Prop :=
  ∀ X : SL(k,F), ∃ g ∈ H, g.val = extend P X.val

def join (P : Block F m l) (Q : Block F l k) : Block F m k where
  put := P.put * Q.put
  get := Q.get * P.get
  split := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc P.get,P.split,Matrix.one_mul,Q.split]

theorem nested (P : Block F m l) (Q : Block F l k) (X : Rect F k k) :
    extend P (extend Q X) = extend (join P Q) X := by
  simp only [extend,add_sub_cancel_left,join,Matrix.mul_assoc]

def entire (F : Type) [Field F] (m : ℕ) : Block F m m := ⟨1,1,Matrix.one_mul _⟩

theorem full : Supports (⊤ : Subgroup SL(m,F)) (entire F m) := by
  intro X
  exact ⟨X,Subgroup.mem_top _,by simp [extend,entire]⟩

def move (A : GL (Fin m) F) (P : Block F m k) : Block F m k where
  put := A.val * P.put
  get := P.get * A⁻¹.val
  split := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc A⁻¹.val,Units.inv_mul,Matrix.one_mul,P.split]

theorem move_val (A : GL (Fin m) F) (P : Block F m k) (X : Rect F k k) :
    A.val * extend P X * A⁻¹.val = extend (move A P) X := by
  simp only [move,extend,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Units.mul_inv,
    Matrix.mul_assoc]

end GI.LogSquared.Star.Linear
