module

public import GITheory.LogSquared.Dense.Rectangle

@[expose] public section

/-!
# One rank-one family and the bracket of two such families
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
open Module
variable {F : Type} [Field F] {a b k n r t : ℕ}
open Matrix
open scoped MatrixGroups
variable {c d : ℕ}

namespace Block
variable {A : Block F n a} {B : Block F n b} {C : Block F n c}
    (H : Subgroup SL(n,F))

theorem family [Finite F] {M N : Block F n (2*k)}
    (h : M.get * A.put = 0) (j : N.get * M.put = 0) (l : N.get * A.put = 0)
    (ha : k ≤ a) (ht : H.index^2 < Nat.card F^(k*(2*k))) :
    ∃ U : AddSubgroup (Vec F a), ∃ W : AddSubgroup (Vec F (2*k)),
      Nat.card F^(a-k) < Nat.card U ∧ Nat.card F^k < Nat.card W ∧
      ∀ u ∈ U, ∀ w ∈ W, vecMulVec u w ∈ allowed H l := by
  let S := (allowed H h).comap cols
  let T := (allowed H j).comap rows
  obtain ⟨i,hi,hj⟩ := rich ha S T ht (loss H h cols) (loss H j rows)
  refine ⟨_,_,hi,hj,fun u hu w hw => ?_⟩
  obtain ⟨X,hx,Y,hy,he⟩ := rectangle S T i hu hw
  rw [← he]
  exact bracket H (h := h) (k := j) l (X := cols X) (Y := rows Y) hx hy

def scaled (u : Vec F a) (w : Vec F b) : F →+ Rect F a b where
  toFun t := vecMulVec u (t • w)
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp only [Matrix.add_apply,vecMulVec_apply,add_smul,Pi.add_apply,mul_add]

theorem combine [Finite F] {h : B.get * A.put = 0} {j : C.get * B.put = 0}
    (l : C.get * A.put = 0) (U W : AddSubgroup (Vec F b))
    (hc : Nat.card F^b < Nat.card U * Nat.card W)
    (u : Vec F a) (w : Vec F c)
    (hu : ∀ x ∈ U, vecMulVec u x ∈ allowed H h)
    (hw : ∀ y ∈ W, vecMulVec y w ∈ allowed H j) (s : F) :
    vecMulVec u (s • w) ∈ allowed H l := by
  let Z := (allowed H l).comap (scaled u w)
  have ht : Z = ⊤ := by
    apply pairing_top U W _ hc
    intro x hx y hy
    have he := bracket H l (hu x hx) (hw y hy)
    rw [vecMulVec_mul_vecMulVec] at he
    exact he
  show s ∈ Z
  rw [ht]
  exact AddSubgroup.mem_top _

end Block
end GI.LogSquared.Dense
