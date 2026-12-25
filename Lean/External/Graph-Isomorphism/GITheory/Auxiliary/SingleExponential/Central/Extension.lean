module

public import GITheory.Auxiliary.SingleExponential.Central.Sections
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

/-!
# A central extension with a prescribed scalar character

Identify pairs of a lift and a matrix when the change of lift is
accompanied by multiplication by its prescribed scalar. A homomorphism
to these classes over the base group then specifies a unique matrix for
each lift. Only those matrices are needed in the computation.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Matrix.GeneralLinearGroup Subgroup

variable {F G E : Type} [Field F] [Group G] [Group E]

structure Extension (F E G : Type) [Field F] [Group E] [Group G] where
  p : E →* G
  onto : Function.Surjective p
  central : p.ker ≤ center E
  χ : p.ker →* Fˣ

namespace Extension

variable (D : Extension F E G) (I : Type) [Fintype I] [DecidableEq I]

abbrev diagonal := D.p.ker.subtype.prod ((scalar I).comp D.χ)

theorem diagonal_central : (D.diagonal I).range ≤ center (E × GL I F) := by
  rintro _ ⟨z,rfl⟩
  apply mem_center_iff.mpr
  intro y
  apply Prod.ext (mem_center_iff.mp (D.central z.property) y.1)
  exact Units.ext (Matrix.scalar_commute (D.χ z).val (fun _ => Commute.all _ _) y.2.val).symm.eq

instance normal : (D.diagonal I).range.Normal := normal_of_le_center (D.diagonal_central I)

abbrev Class := (E × GL I F) ⧸ (D.diagonal I).range

abbrev bundle := QuotientGroup.mk' (D.diagonal I).range

def down : D.Class I →* G :=
  QuotientGroup.lift _ (D.p.comp (MonoidHom.fst E _)) (by
    rintro _ ⟨z,rfl⟩
    exact z.property)

variable {I}

abbrev pair (x : E) (A : GL I F) := D.bundle I (x,A)

theorem down_pair (x : E) (A : GL I F) : D.down I (D.pair x A) = D.p x := rfl

theorem pair_one : D.pair 1 (1 : GL I F) = 1 := map_one (D.bundle I)

theorem pair_mul (x y : E) (A B : GL I F) :
    D.pair x A * D.pair y B = D.pair (x*y) (A*B) :=
  (map_mul (D.bundle I) (x,A) (y,B)).symm

theorem pair_inv (x : E) (A : GL I F) :
    (D.pair x A)⁻¹ = D.pair x⁻¹ A⁻¹ := (map_inv (D.bundle I) (x,A)).symm

theorem pair_pow (x : E) (A : GL I F) (n : ℕ) :
    D.pair x A ^ n = D.pair (x^n) (A^n) := (map_pow (D.bundle I) (x,A) n).symm

theorem diagonal_one (z : D.p.ker) : D.pair z.val (scalar I (D.χ z)) = 1 :=
  (QuotientGroup.eq_one_iff (N := (D.diagonal I).range) _).mpr ⟨z,rfl⟩

theorem injective (x : E) : Function.Injective (D.pair (I := I) x) := by
  intro A B h
  obtain ⟨z,e⟩ := (show (x,A)⁻¹ * (x,B) ∈ (D.diagonal I).range from QuotientGroup.eq.mp h)
  have hz : z = 1 := Subtype.ext ((congrArg Prod.fst e).trans (inv_mul_cancel x))
  have he : scalar I (D.χ z) = A⁻¹ * B := congrArg Prod.snd e
  rw [hz,map_one,map_one] at he
  exact inv_mul_eq_one.mp he.symm

theorem exists_matrix (z : D.Class I) (x : E) (h : D.p x = D.down I z) :
    ∃ A, D.pair x A = z := by
  obtain ⟨⟨y,B⟩,rfl⟩ := QuotientGroup.mk'_surjective (D.diagonal I).range z
  change D.p x = D.p y at h
  let t : D.p.ker := ⟨y⁻¹*x,MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,h,inv_mul_cancel])⟩
  refine ⟨B * scalar I (D.χ t),?_⟩
  have e : y * t.val = x := mul_inv_cancel_left _ _
  rw [← e,← pair_mul,diagonal_one,mul_one]

def value (z : D.Class I) (x : E) (h : D.p x = D.down I z) : GL I F :=
  (D.exists_matrix z x h).choose

theorem recover (z : D.Class I) (x : E) (h : D.p x = D.down I z) :
    D.pair x (D.value z x h) = z := (D.exists_matrix z x h).choose_spec

theorem value_mul (z t : D.Class I) (x y : E) (h : D.p x = D.down I z)
    (k : D.p y = D.down I t) :
    D.value (z*t) (x*y) (by rw [map_mul,map_mul,h,k]) = D.value z x h * D.value t y k := by
  apply D.injective (x*y)
  rw [recover,← pair_mul,recover,recover]

variable (s : G →* D.Class I) (hs : (D.down I).comp s = MonoidHom.id G)

def representation (hs : (D.down I).comp s = MonoidHom.id G) : E →* GL I F where
  toFun x := D.value (s (D.p x)) x (DFunLike.congr_fun hs _).symm
  map_one' := by
    apply D.injective 1
    rw [recover,map_one,map_one,pair_one]
  map_mul' x y := by
    apply D.injective (x*y)
    rw [recover,← pair_mul,recover,recover,map_mul,map_mul]

theorem pair_representation (x : E) : D.pair x (D.representation s hs x) = s (D.p x) :=
  D.recover (s (D.p x)) x (DFunLike.congr_fun hs _).symm

theorem prescribed (z : D.p.ker) : D.representation s hs z.val = scalar I (D.χ z) := by
  apply D.injective z.val
  rw [pair_representation,MonoidHom.mem_ker.mp z.property,map_one,diagonal_one]

end Extension

end GI.Auxiliary.SingleExponential.Central
