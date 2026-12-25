module

public import GIReduce.LogSquared.Coordinates.LineTable
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Transition

@[expose] public section

/-!
# Finite tests for transport of refined labels
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

namespace LineTable

variable {W : Type} [AddCommGroup W] [Module E W]
    (A : LineTable E V) (B : LineTable E W) (e : V ≃ₗ[E] W)

def Sends (i : A.Index) (j : B.Index) : Prop :=
  ∀ x, A.read i x = 0 → B.read j (e x) = 0

def Compatible : Prop := ∀ i, ∃ j, A.Sends B e i j

variable [DecidableEq E]

def factor (i : A.Index) (j : B.Index) := B.read j (e (pivot A.vectors (A.read i)))

def test (i : A.Index) (j : B.Index) : Bool :=
  let c := A.factor B e i j
  A.vectors.all (fun x => decide (B.read j (e x) = c * A.read i x))

variable {A B e} {i : A.Index} {j : B.Index}

theorem Sends.equation (h : A.Sends B e i j) :
    (B.read j).comp e.toLinearMap = A.factor B e i j • A.read i :=
  compare _ (pivot_value A.source (A.ne i)) h

theorem Sends.value (h : A.Sends B e i j) (x : V) :
    B.read j (e x) = A.factor B e i j * A.read i x :=
  LinearMap.congr_fun h.equation x

theorem test_iff : A.test B e i j = true ↔ A.Sends B e i j := by
  simp only [test,List.all_eq_true,decide_eq_true_eq]
  refine ⟨fun h => ?_,fun h x _ => h.value x⟩
  have he : (B.read j).comp e.toLinearMap = A.factor B e i j • A.read i :=
    LinearMap.ext_on A.source (fun x hx => h x hx)
  intro x hx
  change ((B.read j).comp e.toLinearMap) x = 0
  rw [he,LinearMap.smul_apply,hx,smul_zero]

theorem Sends.factor_ne (h : A.Sends B e i j) : A.factor B e i j ≠ 0 := by
  intro he
  obtain ⟨x,hx⟩ := e.surjective (B.lift j 1)
  have hv := h.value x
  rw [hx,B.right_inverse,he,zero_mul] at hv
  exact one_ne_zero hv

theorem Sends.iff_zero (h : A.Sends B e i j) (x : V) :
    B.read j (e x) = 0 ↔ A.read i x = 0 := by
  rw [h.value,mul_eq_zero,or_iff_right h.factor_ne]

theorem Sends.unique (h : A.Sends B e i j) {k : B.Index} (hk : A.Sends B e i k) :
    j = k := by
  apply B.unique
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  exact fun hy => hk x ((h.iff_zero x).mp hy)

theorem Sends.transition (h : A.Sends B e i j) (t : E) :
    A.pieces.transition B.pieces e i j t = A.factor B e i j * t := by
  have he := Pieces.transition_eq A.pieces B.pieces e (i := i) (j := j) h (A.lift i t)
  change A.pieces.transition B.pieces e i j (A.read i (A.lift i t)) =
    B.read j (e (A.lift i t)) at he
  rw [h.value,A.right_inverse] at he
  exact he

end LineTable

end GI.LogSquared.Coordinates

