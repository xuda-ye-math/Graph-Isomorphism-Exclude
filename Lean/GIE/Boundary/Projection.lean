module

public import GIE.Boundary.Restriction

@[expose] public section

/-! # A boundary answer is the image of the entire trial coset -/

noncomputable section
namespace GIE.Boundary

open GI GI.FiniteAlgebra.Transport GIE.Occurrences GIE.Pasting GIE.Closure Equiv

variable {n b : ℕ}

variable {A B : Mark n} {p q : Maps n} {r : Maps b}

theorem agree (hb : amount B ≤ b) (e : Align (slots b A) (slots b B) p r)
    (a : Align (slots b A) (slots b B) q r) (x : Fin n) (hx : B x) : p x = q x := by
  let i : Fin b := ⟨before B x,(before_lt hx).trans_le hb⟩
  have u := (e x i).mpr ⟨hx,rfl⟩
  have v := (a x i).mpr ⟨hx,rfl⟩
  exact distinct u.1 v.1 (u.2.trans v.2.symm)

theorem adjust (a : Shows A B p r) (e : MapsTo A B q) (h : ∀ x, B x → p x = q x) :
    Shows A B q r := by
  refine ⟨e,?_,a.rest⟩
  intro x i
  by_cases v : B x
  · rw [← h x v]
    exact a.align x i
  · simp [slots,e x,v]

structure Projection (A B : Mark n) (b : ℕ) where
  bound : amount A ≤ b
  z : GeneratorCoset (Maps n)
  maps : ∀ p ∈ z.solutions, MapsTo A B p

namespace Projection

variable (d : Projection A B b)

abbrev K := listGroup d.z.generators

theorem root : MapsTo A B d.z.rep := d.maps _ (mem_rightSet_self ..)

theorem each (g : d.K) : MapsTo A A g.val := by
  have u := (d.maps _ (Fiber.in_old rfl g)).mul d.root.symm
  rwa [mul_inv_cancel_right] at u

def hom : d.K →* Maps b where
  toFun g := restrict (d.each g) d.bound
  map_one' := (restriction _ _).unique (Shows.one _)
  map_mul' g h := (restriction _ _).unique ((restriction (d.each g) d.bound).mul
    (restriction (d.each h) d.bound))

def rep := restrict d.root d.bound

def generators := asMembers (listGroup d.z.generators) d.z.generators rfl

def result : GeneratorCoset (Maps b) := ⟨d.generators.map d.hom,d.rep⟩

theorem generated : listGroup d.result.generators = d.hom.range := by
  rw [result,listGroup_map,generators,asMembers_generated,Subgroup.map_top]

theorem exact {v : Maps b} : v ∈ d.result.solutions ↔ ∃ g ∈ d.z.solutions, Shows A B g v := by
  rw [GeneratorCoset.solutions,mem_rightSet,d.generated]
  constructor
  · rintro ⟨g,e⟩
    have h : d.hom g * d.rep = v := (eq_mul_inv_iff_mul_eq.mp e)
    rw [← h]
    exact ⟨_,Fiber.in_old rfl g,(restriction (d.each g) d.bound).mul
      (restriction d.root d.bound)⟩
  · rintro ⟨p,h,e⟩
    let g : d.K := ⟨p*d.z.rep⁻¹,h⟩
    exact ⟨g,(restriction (d.each g) d.bound).unique
      (e.mul (restriction d.root d.bound).symm)⟩

end Projection

end GIE.Boundary
