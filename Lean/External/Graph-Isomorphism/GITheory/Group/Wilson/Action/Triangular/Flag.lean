module

public import GITheory.Group.Wilson.Action.Roots
public import Mathlib.GroupTheory.PGroup

@[expose] public section

/-!
# Coordinates and powers for opposite flags

A level can contain several coordinates. In particular the two zero
weights can share a level, allowing the second Weyl involution to
mix them. A map of depth one is the identity on each successive
quotient. In characteristic two squaring doubles the depth.
-/

namespace GI.Wilson.Triangular

open Point

variable {F : Type*} [Field F]

/-- A depth of zero gives flag preservation. Positive depth bounds
the displacement of a vector by the map minus the identity. -/
def Depth (r : Point → ℕ) (n : ℕ) (g : Ambient F) : Prop :=
  ∀ (x : Space F) (i : Point), (∀ j, r i + n ≤ r j → x j = 0) → g x i = x i

variable {r s : Point → ℕ} {n m : ℕ} {g h : Ambient F}

theorem Depth.weaken (hg : Depth r n g) (hle : m ≤ n) : Depth r m g := by
  intro x i hx
  exact hg x i fun j hj => hx j (by omega)

theorem Depth.mul (hg : Depth r n g) (hh : Depth r n h) : Depth r n (g*h) := by
  intro x i hx
  rw [mul_apply_eq_comp]
  refine (hg (h x) i ?_).trans (hh x i hx)
  intro j hj
  exact (hh x j (fun k hk => hx k (by omega))).trans (hx j hj)

/-- The subgroup is defined using both directions of a flag map.
This construction does not require a finite field. -/
def flag (F : Type*) [Field F] (r : Point → ℕ) (n : ℕ) : Subgroup (Ambient F) where
  carrier := {g | Depth r n g ∧ Depth r n g⁻¹}
  one_mem' := by
    simp only [Set.mem_ofPred_eq,inv_one,and_self]
    exact fun _ _ _ => rfl
  mul_mem' := by
    rintro a b ⟨ha,hai⟩ ⟨hb,hbi⟩
    exact ⟨ha.mul hb,by rw [mul_inv_rev]; exact hbi.mul hai⟩
  inv_mem' := by
    rintro a ⟨ha,hai⟩
    exact ⟨hai,by rw [inv_inv]; exact ha⟩

theorem flag_anti (F : Type*) [Field F] (r : Point → ℕ) (hle : m ≤ n) :
    flag F r n ≤ flag F r m := by
  rintro _ ⟨ha,hai⟩
  exact ⟨ha.weaken hle,hai.weaken hle⟩

theorem separation (opp : ∀ i j, s i < s j → r j < r i)
    (hu : Depth r 0 g) (hl : Depth s 1 g) : g = 1 := by
  apply LinearEquiv.ext
  intro x
  change g x = x
  funext i
  let y : Space F := fun j => if r i ≤ r j then 0 else x j
  have hy : g y i = y i := hu y i fun j hj => ite_eq_left hj
  have hz : g (x-y) i = (x-y) i := by
    apply hl
    intro j hj
    rw [Pi.sub_apply,show y j = x j from ite_eq_right (not_le.mpr (opp i j hj)),sub_self]
  rw [map_sub,Pi.sub_apply,Pi.sub_apply,hy] at hz
  exact (sub_add_cancel _ (y i)).symm.trans
    ((congrArg (· + y i) hz).trans (sub_add_cancel _ _))

variable [CharP F 2]

theorem Depth.square (hg : Depth r n g) : Depth r (n+n) (g^2) := by
  intro x i hx
  have he : g (g x + x) i = (g x + x) i := by
    apply hg
    intro j hj
    rw [Pi.add_apply,hg x j (fun k hk => hx k (by omega)),CharTwo.add_self_eq_zero]
  rw [map_add,Pi.add_apply,Pi.add_apply] at he
  rw [pow_two,mul_apply_eq_comp]
  exact add_right_cancel (he.trans (add_comm _ _))

theorem Depth.pow_two (hg : Depth r 1 g) (k : ℕ) : Depth r (2^k) (g^(2^k)) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    rw [pow_succ,pow_mul,mul_two]
    exact ih.square

theorem Depth.pow_eq_one (hg : Depth r 1 g) (k : ℕ) (hb : ∀ i, r i < 2^k) :
    g^(2^k) = 1 := by
  apply LinearEquiv.ext
  intro x
  change (g ^ (2^k)) x = x
  funext i
  exact hg.pow_two k x i fun j hj => False.elim ((hb j).not_ge (by omega))

end GI.Wilson.Triangular
