module

public import GITheory.LogSquared.Polar.Threshold

@[expose] public section

/-!
# Two elementary congruence differences

Work on the parameter matrix before symmetrization. Its reverse entry
can vanish even in characteristic two. A second difference then
isolates one matrix unit with an arbitrary scalar coefficient.
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix
open scoped MatrixGroups
variable {F : Type} [Field F] {k : ℕ}
    {i j p q : Fin k}

abbrev Square (F : Type) (k : ℕ) := Matrix (Fin k) (Fin k) F

def changeBy (p i : Fin k) (s t : F) (X : Square F k) : Square F k :=
  transvection p i s * X * transvection i p t - X

theorem off (X : Square F k) (s t : F) {u v : Fin k} (hu : u ≠ p) (hv : v ≠ p) :
    changeBy p i s t X u v = 0 := by
  rw [changeBy,Matrix.sub_apply,mul_transvection_apply_of_ne _ _ _ _ hv,
    transvection_mul_apply_of_ne _ _ _ _ hu,sub_self]

theorem horizontal (X : Square F k) (s t : F) {v : Fin k} (hv : v ≠ p) :
    changeBy p i s t X p v = s * X i v := by
  rw [changeBy,Matrix.sub_apply,mul_transvection_apply_of_ne _ _ _ _ hv,
    transvection_mul_apply_same,add_sub_cancel_left]

theorem vertical (X : Square F k) (s t : F) {u : Fin k} (hu : u ≠ p) :
    changeBy p i s t X u p = t * X u i := by
  rw [changeBy,Matrix.sub_apply,mul_transvection_apply_same,transvection_mul_apply_of_ne _ _ _ _ hu,
    transvection_mul_apply_of_ne _ _ _ _ hu,add_sub_cancel_left]

theorem corner (X : Square F k) (s t : F) :
    changeBy p i s t X p p = s * X i p + t * (X p i + s * X i i) := by
  rw [changeBy,Matrix.sub_apply,mul_transvection_apply_same,transvection_mul_apply_same,
    transvection_mul_apply_same,add_assoc,add_sub_cancel_left]

theorem isolate (X : Square F k) (s t : F)
    (hp : j ≠ p) (hq : q ≠ p) (hz : X j i = 0) :
    changeBy q j 1 1 (changeBy p i s t X) = single p q (s * X i j) := by
  ext u v
  rw [single_apply]
  by_cases hu : u = q
  · subst u
    by_cases hv : v = q
    · subst v
      rw [corner,off X s t hp hq,off X s t hq hp,off X s t hp hp]
      simp [hq.symm]
    rw [horizontal _ _ _ hv]
    by_cases he : v = p
    · subst v
      rw [vertical _ _ _ hp,hz]
      simp [hq.symm]
    rw [off X s t hp he]
    simp [hq.symm]
  by_cases hv : v = q
  · subst v
    rw [vertical _ _ _ hu]
    by_cases he : u = p
    · subst u
      rw [horizontal _ _ _ hp]
      simp
    rw [off X s t he hp]
    simp [Ne.symm he]
  rw [off _ _ _ hu hv]
  simp [Ne.symm hv]

end GI.LogSquared.Polar
