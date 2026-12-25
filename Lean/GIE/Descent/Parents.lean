module

public import GIE.Descent.Totals

@[expose] public section

/-! # Only occupied cosets are needed at a coarser level -/

noncomputable section
namespace GIE.Descent

open GI GIE.Labels GI.FiniteAlgebra.Transport Equiv
open GIE.Records (Weighted)

variable {b : ℕ} {R J : Subgroup (Map b)} {f g : Map b}
  {X Y Z : List (Row b)}

def name (R : Subgroup (Map b)) (f : Map b) (x : Row b) : Key b :=
  (x.color, RightSet R (x.rep * f))

def Carries (R : Subgroup (Map b)) (X Y : List (Row b)) (f : Map b) :=
  Equal X Y (name R f) (name R 1)

theorem cosets (R : Subgroup (Map b)) (x y : Map b) :
    RightSet R x = RightSet R y ↔ x * y⁻¹ ∈ R := by
  rw [eq_comm,rightSet_eq_iff,mem_rightSet]
  simp

theorem related (R : Subgroup (Map b)) (f g : Map b) (x y : Row b) :
    name R f x = name R g y ↔ x.color = y.color ∧ (x.rep*f)*(y.rep*g)⁻¹ ∈ R := by
  rw [name,name,Prod.mk.injEq,cosets]

theorem Equal.shift (h : Equal X Y (name R f) (name R g)) (u : Map b) :
    Equal X Y (name R (f*u)) (name R (g*u)) := by
  apply h.via (fun q => move q u)
  all_goals
    intro x _
    refine Prod.ext rfl ?_
    ext a
    simp [move,name,RightSet,mul_assoc]

theorem Carries.align (u : Map b) :
    Carries R X Y (g*u) ↔ Equal X Y (name R g) (name R u⁻¹) := by
  constructor
  · intro h
    simpa only [mul_inv_cancel_right,one_mul] using Equal.shift h u⁻¹
  · intro h
    simpa only [Carries,inv_mul_cancel] using h.shift u

theorem Carries.refl (R : Subgroup (Map b)) (X : List (Row b)) : Carries R X X 1 := fun _ => rfl

theorem Carries.symm (h : Carries R X Y f) : Carries R Y X f⁻¹ := by
  have a : Equal X Y (name R 1) (name R f⁻¹) :=
    (Carries.align f).mp (by simpa using h)
  exact fun y => (a y).symm

theorem Carries.mul (h : Carries R X Y f) (v : Carries R Y Z g) : Carries R X Z (f*g) := by
  have p : Equal X Y (name R (f*g)) (name R g) := by
    simpa only [one_mul] using Equal.shift h g
  exact fun y => (p y).trans (v y)

theorem Carries.up (h : Carries J X Y f) (e : J ≤ R) : Carries R X Y f := by
  apply lift_pair _ _ _ h
  all_goals
    intro x _ y _ p
    rw [related] at p ⊢
    exact ⟨p.1,e p.2⟩

def Live (X : List (Row b)) := ∀ x ∈ X, 0 < x.weight

theorem Carries.present (h : Carries R X Y f) (a : Live X) {x : Row b} (u : x ∈ X) :
    ∃ y ∈ Y, RightSet R (x.rep*f) = RightSet R y.rep := by
  have p := contribute (F := name R f) u (a _ u)
  rw [h _] at p
  obtain ⟨y,v,e⟩ := support p
  exact ⟨y,v,by simpa only [name,mul_one] using (Prod.mk.inj e.symm).2⟩

theorem Carries.top (X Y : List (Row b)) (f : Map b) : Carries ⊤ X Y f ↔ Carries ⊤ X Y 1 := by
  apply rekey
  all_goals intros; simp [related]

end GIE.Descent
