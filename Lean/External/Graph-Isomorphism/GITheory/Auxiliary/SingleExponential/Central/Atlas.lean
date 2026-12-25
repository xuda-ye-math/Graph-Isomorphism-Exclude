module

public import GITheory.Auxiliary.SingleExponential.Central.Prefix

@[expose] public section

/-!
# Cosets at reachable cuts

Each cut is fixed throughout the group action. Its points form one orbit
of right cosets. The projection to the remaining letters gives a cocycle,
equal to the group element at the empty cut and trivial at the full cut.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Cut

open Equiv GI.Position.Batches.Mixed

variable {X : Type} [DecidableEq X] [Fintype X] {K : Subgroup (Perm X)}

structure Atlas (K : Subgroup (Perm X)) where
  J : Type
  [enum : Fintype J]
  [test : DecidableEq J]
  part : J → Finset X
  r : J → K
  reachable : ∀ j, Reach K (part j)
  normalized : ∀ j, part j = ∅ → r j = 1
  locate : ∀ A, Reach K A → ∀ k : K,
    ∃! j, part j = A ∧ (k * (r j)⁻¹).val ∈ group K A

attribute [instance] Atlas.enum Atlas.test

namespace Atlas

variable (T : Atlas K)

def point (A : Finset X) (h : Reach K A) (k : K) : T.J :=
  (T.locate A h k).choose

variable {A : Finset X} {h : Reach K A} {k : K} {j : T.J}

theorem point_iff : T.point A h k = j ↔
    T.part j = A ∧ (k * (T.r j)⁻¹).val ∈ group K A := by
  exact ⟨fun e => e ▸ (T.locate A h k).choose_spec.1,
    fun hj => ((T.locate A h k).choose_spec.2 j hj).symm⟩

@[simp] theorem region (A : Finset X) (h : Reach K A) (k : K) :
    T.part (T.point A h k) = A := (T.point_iff.mp rfl).1

theorem belongs (A : Finset X) (h : Reach K A) (k : K) :
    (k * (T.r (T.point A h k))⁻¹).val ∈ group K A := (T.point_iff.mp rfl).2

theorem same {b : K} (he : (k * b⁻¹).val ∈ group K A) :
    T.point A h k = T.point A h b := by
  refine T.point_iff.mpr ⟨T.region _ _ _,?_⟩
  have hu := (group K A).mul_mem he (T.belongs A h b)
  rw [← Subgroup.coe_mul,mul_assoc,inv_mul_cancel_left] at hu
  exact hu

@[simp] theorem self (j : T.J) : T.point (T.part j) (T.reachable j) (T.r j) = j :=
  T.point_iff.mpr ⟨rfl,by rw [mul_inv_cancel]; exact (group K _).one_mem⟩

def shift : RightAction K T.J where
  act j g := T.point (T.part j) (T.reachable j) (T.r j * g)
  act_one j := by rw [mul_one,T.self]
  act_mul j g k := by
    let y := T.point (T.part j) (T.reachable j) (T.r j * g)
    refine T.point_iff.mpr ⟨(T.region (T.part y) _ _).trans (T.region _ _ _),?_⟩
    have t := T.belongs (T.part y) (T.reachable y) (T.r y * k)
    have hy : T.part y = T.part j := T.region _ _ _
    have u := (group K (T.part j)).mul_mem
      (T.belongs _ (T.reachable j) (T.r j * g)) (show
        (T.r y * k * (T.r (T.point (T.part y) (T.reachable y) (T.r y * k)))⁻¹).val ∈
          group K (T.part j) from hy ▸ t)
    rw [← Subgroup.coe_mul] at u
    simpa only [mul_assoc,inv_mul_cancel_left,y] using u

@[simp] theorem part_shift (j : T.J) (g : K) : T.part (T.shift.act j g) = T.part j :=
  T.region _ (T.reachable j) (T.r j * g)

def ratio (j : T.J) (g : K) : group K (T.part j) :=
  ⟨_,T.belongs _ (T.reachable j) (T.r j * g)⟩

def step (j : T.J) (g : K) : K := remaining K (T.part j) (T.ratio j g)

theorem step_on (j : T.J) (g : K) {x : X} (hx : x ∈ T.part j) :
    (T.step j g).val x = x := on _ hx

theorem step_off (j : T.J) (g : K) {x : X} (hx : x ∉ T.part j) :
    (T.step j g).val x = (T.r j * g * (T.r (T.shift.act j g))⁻¹).val x := off _ hx

theorem cocycle (j : T.J) (g k : K) :
    T.step j (g*k) = T.step j g * T.step (T.shift.act j g) k := by
  apply Subtype.ext
  ext x
  rw [Subgroup.coe_mul,Perm.mul_apply]
  by_cases hx : x ∈ T.part j
  · rw [T.step_on _ _ hx,T.step_on _ _ (show x ∈ T.part (T.shift.act j g) by simpa),
      T.step_on _ _ hx]
  have he : x ∉ T.part (T.shift.act j g) := by simpa
  have hy := mt (independent.fixed _ (T.ratio (T.shift.act j g) k).property x).mp he
  change (T.r (T.shift.act j g) * k * (T.r (T.shift.act (T.shift.act j g) k))⁻¹).val x ∉
    T.part (T.shift.act j g) at hy
  rw [T.part_shift] at hy
  rw [T.step_off _ _ hx,T.step_off _ _ he,T.step_off _ _ hy,← Perm.mul_apply,
    ← Subgroup.coe_mul]
  simp only [T.shift.act_mul,mul_assoc,inv_mul_cancel_left]

def start := T.point ∅ .empty 1

def finish := T.point Finset.univ (full K) 1

@[simp] theorem part_start : T.part T.start = ∅ := T.region _ _ _

@[simp] theorem part_finish : T.part T.finish = Finset.univ := T.region _ _ _

theorem start_iff : T.start = j ↔ T.part j = ∅ := by
  rw [start,point_iff,at_empty]
  exact and_iff_left (Subtype.property _)

theorem finish_iff : T.finish = j ↔ T.part j = Finset.univ := by
  rw [finish,point_iff,at_full]
  exact and_iff_left (Subtype.property _)

@[simp] theorem shift_start (g : K) : T.shift.act T.start g = T.start :=
  (T.start_iff.mpr (by simp)).symm

@[simp] theorem shift_finish (g : K) : T.shift.act T.finish g = T.finish :=
  (T.finish_iff.mpr (by simp)).symm

@[simp] theorem first (g : K) : T.step T.start g = g := by
  apply Subtype.ext
  ext x
  rw [T.step_off _ _ (by simp),T.shift_start,T.normalized _ T.part_start]
  simp

@[simp] theorem last (g : K) : T.step T.finish g = 1 :=
  Subtype.ext (Perm.ext fun x => T.step_on _ _ (by simp))

end Atlas
end GI.Auxiliary.SingleExponential.Central.Cut
