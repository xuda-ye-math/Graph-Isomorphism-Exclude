module

public import GITheory.LogSquared.Dense.Five

@[expose] public section

/-!
# Realizing the five blocks on consecutive coordinates
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
open Module
variable {F : Type} [Field F] {a b k n r t : ℕ}
open Matrix
open scoped MatrixGroups
variable {c d : ℕ}

namespace Block

def offset (u : ℕ) (h : u+a ≤ n) (i : Fin a) : Fin n := ⟨u+i.val,by omega⟩

def interval (F : Type) [Field F] (u a n : ℕ) (h : u+a ≤ n) : Block F n a where
  put := Matrix.of fun i j => if i = offset u h j then 1 else 0
  get := Matrix.of fun j i => if i = offset u h j then 1 else 0
  split := by
    ext i j
    have he : offset u h j = offset u h i ↔ i = j := by simp [offset,Fin.ext_iff,eq_comm]
    simp [Matrix.mul_apply,Matrix.one_apply,he]

theorem apart {u v : ℕ} {h : u+a ≤ n} {k : v+b ≤ n} (hsep : u+a ≤ v) :
    (interval F v b n k).get * (interval F u a n h).put = 0 := by
  ext i j
  have hn : offset v k i ≠ offset u h j := by
    intro he
    have he' : v + i.val = u + j.val := congrArg Fin.val he
    omega
  simp [interval,Matrix.mul_apply,hn.symm]

theorem consecutive [Finite F] (H : Subgroup SL(n,F)) (ha : a + 8*k = n) (hk : k ≤ a)
    (ht : H.index^2 < Nat.card F^(k*(2*k))) :
    ∃ f : Vec F n →ₗ[F] F, f ≠ 0 ∧ a-k < finrank F (directions (natural H) f) := by
  exact five H
    (A := interval F 0 a n (by omega))
    (M := interval F a (2*k) n (by omega))
    (N := interval F (a+2*k) (2*k) n (by omega))
    (P := interval F (a+4*k) (2*k) n (by omega))
    (Q := interval F (a+6*k) (2*k) n (by omega))
    (apart (by omega)) (apart (by omega)) (apart (by omega))
    (apart (by omega)) (apart (by omega)) (apart (by omega)) (apart (by omega)) hk ht

end Block
end GI.LogSquared.Dense
