module

public import GITheory.Table.Branches
public import GITheory.Bound.Intersection.WreathGenerators

@[expose] public section

/-!
# Aligning a compatible table in one wreath product

Choose one perfect matching and an entry witness on every matched edge.
After translating each chosen column, the admissible local maps compose,
contain the diagonal identities and are closed under inversion. These are
exactly the conditions needed for the independent wreath subgroup.
-/

namespace GI.Tables

variable {G : Type} [Group G] {n : ℕ} {T : Table G (Fin n)}

structure Frame (T : Table G (Fin n)) where
  columns : Equiv.Perm (Fin n)
  rep : Fin n → G
  valid : ∀ i, rep i ∈ T i (columns i)
  closed : Rectangle T

namespace Frame

variable (f : Frame T) {i j k : Fin n} {a b : G}

def Link (i j : Fin n) (a : G) := a * f.rep j ∈ T i (f.columns j)

theorem identity (i : Fin n) : f.Link i i 1 := by
  rw [Link, one_mul]
  exact f.valid _

theorem inverse (h : f.Link i j a) : f.Link j i a⁻¹ := by
  have he := f.closed (f.valid j) h (f.valid i)
  rw [mul_inv_rev, mul_inv_cancel_left] at he
  exact he

theorem compose (ha : f.Link i j a) (hb : f.Link j k b) : f.Link i k (a * b) := by
  have he := f.closed ha (f.valid j) hb
  rw [mul_inv_cancel_right, ← mul_assoc] at he
  exact he

def independent : Subgroup (Wreath G (Fin n)) where
  carrier := {w | ∀ i, f.Link i (w.outer⁻¹ i) (w.base i)}
  one_mem' := f.identity
  mul_mem' {x y} hx hy i := by
    rw [Wreath.mul_outer, mul_inv_rev, Equiv.Perm.mul_apply, Wreath.mul_base]
    exact f.compose (hx i) (hy _)
  inv_mem' {x} hx i := by
    rw [Wreath.inv_outer, inv_inv, Wreath.inv_base]
    have he := hx (x.outer i)
    rw [show x.outer⁻¹ (x.outer i) = i from x.outer.symm_apply_apply i] at he
    exact f.inverse he

theorem independent_iff (w : Wreath G (Fin n)) :
    w ∈ f.independent ↔ ∀ i, f.Link i (w.outer⁻¹ i) (w.base i) := Iff.rfl

def shift : Wreath G (Fin n) := ⟨f.rep, f.columns⁻¹⟩

theorem rightSet_iff (w : Wreath G (Fin n)) :
    w ∈ RightSet f.independent f.shift ↔ ∀ i, w.base i ∈ T i (w.outer⁻¹ i) := by
  rw [mem_rightSet, independent_iff]
  apply forall_congr'
  intro i
  simp [Link, shift, mul_inv_rev, Equiv.Perm.mul_apply]

end Frame

def diagonal (ρ : RightAction G (Fin n)) : G →* Wreath G (Fin n) where
  toFun g := ⟨fun _ => g, ρ.toPerm g⟩
  map_one' := Wreath.ext rfl (map_one ρ.toPerm)
  map_mul' g h := Wreath.ext rfl (map_mul ρ.toPerm g h)

theorem diagonal_injective (ρ : RightAction G (Fin n)) (hn : 1 ≤ n) :
    Function.Injective (diagonal ρ) := by
  intro g h he
  exact congrFun (congrArg Wreath.base he) ⟨0, hn⟩

theorem Frame.diagonal_iff (f : Frame T) (ρ : RightAction G (Fin n)) (g : G) :
    diagonal ρ g ∈ RightSet f.independent f.shift ↔ g ∈ Matches ρ T := by
  rw [f.rightSet_iff]
  simp only [diagonal, MonoidHom.coe_mk, OneHom.coe_mk, RightAction.inv_toPerm_apply]
  rfl

end GI.Tables
