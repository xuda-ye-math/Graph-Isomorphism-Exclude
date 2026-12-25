module

public import GITheory.Auxiliary.SingleExponential.Components.Demand
public import GITheory.Auxiliary.SingleExponential.Components.Subfields.Span

@[expose] public section

/-!
# Enlarging leaf kernels to their center closures

Transport along a motion conjugates each leaf kernel to the next via an
algebra equivalence between corners. Consequently, the center closure of
the kernels is transported by the same witnesses, and on a transitive
action either all center closures are proper or all equal the full
corner. In the proper case, enlarging every kernel to its center closure
produces a valid necessary demand with unchanged cardinality and corner
dimension whose kernels contain the full corner centers.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Subfields

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open Ideals Aggregate Module

section Leaves

variable {F G I Z : Type*} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type*} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c)

/-- The algebra equivalence carrying the corner at `σ.act z g` to the corner at `z`
via the motion pullback followed by conjugation by `D.U z g`. -/
def stepEquiv (z : Z) (g : G) : C (c (σ.act z g)) ≃ₐ[F] C (c z) :=
  (M.pull (D.step z g)).trans (conjAlgEquiv (D.U z g))

@[simp] theorem stepEquiv_apply (z : Z) (g : G) (x : C (c (σ.act z g))) :
    stepEquiv D z g x = (D.U z g).val * M.pull (D.step z g) x * ((D.U z g)⁻¹).val := rfl

theorem map_K_stepEquiv (z : Z) (g : G) :
    (D.K (σ.act z g)).map (stepEquiv D z g).toAlgHom = D.K z := by
  ext y
  obtain ⟨x, rfl⟩ := (stepEquiv D z g).surjective y
  constructor
  · rintro ⟨x', hx', he⟩
    have hxx : x' = x := (stepEquiv D z g).injective he
    rw [← hxx]
    exact (D.normal z g x').mp hx'
  · intro hy
    exact ⟨x, (D.normal z g x).mpr hy, rfl⟩

/-- Transporting a leaf kernel along a group step yields an algebra equivalence between kernels. -/
def kernelStepEquiv (z : Z) (g : G) : D.K (σ.act z g) ≃ₐ[F] D.K z where
  toFun x := ⟨stepEquiv D z g x.val, (D.normal z g x.val).mp x.property⟩
  invFun y :=
    ⟨(stepEquiv D z g).symm y.val,
      (D.normal z g ((stepEquiv D z g).symm y.val)).mpr (by
        change stepEquiv D z g ((stepEquiv D z g).symm y.val) ∈ D.K z
        rw [(stepEquiv D z g).apply_symm_apply]
        exact y.property)⟩
  left_inv x := Subtype.ext ((stepEquiv D z g).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((stepEquiv D z g).apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (map_mul (stepEquiv D z g) x.val y.val)
  map_add' x y := Subtype.ext (map_add (stepEquiv D z g) x.val y.val)
  commutes' r := Subtype.ext ((stepEquiv D z g).commutes r)

theorem normal_centerClosure (z : Z) (g : G) (x : C (c (σ.act z g))) :
    x ∈ centerClosure (D.K (σ.act z g)) ↔
      (D.U z g).val * M.pull (D.step z g) x * ((D.U z g)⁻¹).val ∈ centerClosure (D.K z) := by
  have hmap :
      (centerClosure (D.K (σ.act z g))).map (stepEquiv D z g).toAlgHom = centerClosure (D.K z) := by
    rw [map_centerClosure, map_K_stepEquiv]
  change x ∈ centerClosure (D.K (σ.act z g)) ↔ stepEquiv D z g x ∈ centerClosure (D.K z)
  rw [← hmap]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x', hx', he⟩
    exact ((stepEquiv D z g).injective he) ▸ hx'

theorem centerClosure_eq_top_iff_step (z : Z) (g : G) :
    centerClosure (D.K (σ.act z g)) = ⊤ ↔ centerClosure (D.K z) = ⊤ := by
  rw [← map_K_stepEquiv D z g]
  exact (centerClosure_map_eq_top_iff (stepEquiv D z g) (D.K (σ.act z g))).symm

theorem centerClosure_eq_top_iff_of_trans (htrans : ∀ z w, ∃ g, σ.act z g = w) (z w : Z) :
    centerClosure (D.K z) = ⊤ ↔ centerClosure (D.K w) = ⊤ := by
  obtain ⟨g, rfl⟩ := htrans z w
  exact (centerClosure_eq_top_iff_step D z g).symm

theorem centerClosure_ne_top_all (htrans : ∀ z w, ∃ g, σ.act z g = w)
    {z₀ : Z} (h : centerClosure (D.K z₀) ≠ ⊤) (z : Z) :
    centerClosure (D.K z) ≠ ⊤ := fun hz =>
  h ((centerClosure_eq_top_iff_of_trans D htrans z₀ z).mpr hz)

theorem kernelEquiv_of_trans (htrans : ∀ z w, ∃ g, σ.act z g = w) (z w : Z) :
    Nonempty (D.K z ≃ₐ[F] D.K w) := by
  obtain ⟨g, rfl⟩ := htrans z w
  exact ⟨(kernelStepEquiv D z g).symm⟩

/-- Enlarge every leaf kernel to its center closure when all center closures are proper. -/
def enlargeLeaves (hproper : ∀ z, centerClosure (D.K z) ≠ ⊤) : Leaves M σ c where
  equivariance := D.equivariance
  K z := centerClosure (D.K z)
  proper := hproper
  U := D.U
  V := D.V
  identity z := le_centerClosure (D.K z) (D.identity z)
  product z g h := le_centerClosure (D.K z) (D.product z g h)
  normal := normal_centerClosure D

theorem enlargeLeaves_S_subset (hproper : ∀ z, centerClosure (D.K z) ≠ ⊤)
    (z : Z) (g : G) : D.S z g ⊆ (enlargeLeaves D hproper).S z g :=
  fun _ ha => le_centerClosure (D.K z) ha

theorem enlargeLeaves_T_subset (hproper : ∀ z, centerClosure (D.K z) ≠ ⊤)
    (z : Z) (g : G) : D.T z g ⊆ (enlargeLeaves D hproper).T z g := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, enlargeLeaves_S_subset D hproper z g ha, rfl⟩

theorem center_le_enlargeLeaves (hproper : ∀ z, centerClosure (D.K z) ≠ ⊤) (z : Z) :
    Subalgebra.center F (C (c z)) ≤ (enlargeLeaves D hproper).K z :=
  center_le_centerClosure (D.K z)

end Leaves

section Demand

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand}

/-- Enlarge a transitive demand to center-closed leaf kernels when the first leaf's
center closure is proper. -/
def enlargeDemand (A : Demand P R x y d)
    (hproper : centerClosure (A.rules.K A.first) ≠ ⊤) : Demand P R x y d where
  n := A.n
  pos := A.pos
  action := A.action
  trans := A.trans
  c := A.c
  rules := enlargeLeaves A.rules (centerClosure_ne_top_all A.rules A.trans hproper)
  source h i := enlargeLeaves_S_subset A.rules _ i _ (A.source h i)
  target h i := enlargeLeaves_T_subset A.rules _ i _ (A.target h i)

theorem enlargeDemand_n (A : Demand P R x y d)
    (hproper : centerClosure (A.rules.K A.first) ≠ ⊤) :
    (enlargeDemand A hproper).n = A.n := rfl

theorem enlargeDemand_n_le_sq (A : Demand P R x y d)
    (hproper : centerClosure (A.rules.K A.first) ≠ ⊤) :
    (enlargeDemand A hproper).n ≤ A.n ^ 2 := by
  rw [enlargeDemand_n, sq]
  exact Nat.le_mul_of_pos_right A.n A.pos

theorem enlargeDemand_size (A : Demand P R x y d)
    (hproper : centerClosure (A.rules.K A.first) ≠ ⊤) :
    (enlargeDemand A hproper).size = A.size := rfl

theorem center_le_enlargeDemand (A : Demand P R x y d)
    (hproper : centerClosure (A.rules.K A.first) ≠ ⊤) (i : (enlargeDemand A hproper).Index) :
    Subalgebra.center F (Corner ((enlargeDemand A hproper).c i)) ≤
      (enlargeDemand A hproper).rules.K i :=
  center_le_enlargeLeaves A.rules _ i

end Demand

end GI.Auxiliary.SingleExponential.Components.Subfields
