module

public import GITheory.Abelian.Preliminary.Moves

@[expose] public section

/-!
# Invariance of the linked subgroup

Conjugation by the first source permutes projection-kernel classes.
Only the centralizer membership criterion is needed to track the action
on a class, independently of the chosen coordinate identifications.
-/

namespace GI.Abelian.Preliminary.Direct

open Subgroup

variable {G Q I : Type*} [Group G] [Group Q] {K : I → Type} [∀ i, Group (K i)]
    (π : G →* Q) (e : π.ker ≃* (∀ i, K i)) (A : Subgroup G)
    (E : ∀ i, Subgroup (K i)) [∀ i, (E i).Normal]

def linkedGroup : Subgroup π.ker where
  carrier := {x | Linked E (coordinate π e A) (e x)}
  one_mem' := by
    change Linked E (coordinate π e A) (e 1)
    rw [map_one]
    exact linked_one _ _
  mul_mem' := by
    intro x y hx hy i
    obtain ⟨a,ha⟩ := hx i
    obtain ⟨b,hb⟩ := hy i
    refine ⟨a*b,fun j hj => ?_⟩
    rw [map_mul,ha j hj,hb j hj,map_mul e,Pi.mul_apply,map_mul]
  inv_mem' := by
    intro x hx i
    obtain ⟨a,ha⟩ := hx i
    refine ⟨a⁻¹,fun j hj => ?_⟩
    rw [map_inv,ha j hj,map_inv e,Pi.inv_apply,map_inv]

theorem linked_source : source π A ≤ linkedGroup π e A E := by
  intro x hx i
  exact ⟨⟨x,hx⟩,fun _ _ => rfl⟩

theorem block_iff (i : I) (d : source π A) :
    d ∈ blocks E (coordinate π e A) i ↔
      e d.val i ∈ centralizer (E i : Set (K i)) :=
  central_iff _ _

theorem linked_test (i : I) (d : source π A) (x : π.ker) :
    row E (coordinate π e A) i d = action (E i) (e x i) ↔
      e (d.val*x⁻¹) i ∈ centralizer (E i : Set (K i)) := by
  rw [← central_iff,map_mul e,map_inv e,Pi.mul_apply,Pi.inv_apply,map_mul,map_inv,mul_inv_eq_one]
  rfl

def conjugate {g : G} (hg : g ∈ A) (d : source π A) : source π A :=
  ⟨MulAut.conjNormal g d.val,show g * d.val.val * g⁻¹ ∈ A from
    A.mul_mem (A.mul_mem hg d.property) (A.inv_mem hg)⟩

variable [∀ i, Finite (K i)] (m : Moves π e) (h : ∀ i, Heavy.Accept (E i))
include m h

theorem linked_conj {g : G} (hg : g ∈ A) {x : π.ker} (hx : x ∈ linkedGroup π e A E) :
    MulAut.conjNormal g x ∈ linkedGroup π e A E := by
  intro i
  obtain ⟨j,hj⟩ := m.transport h g i
  obtain ⟨d,hd⟩ := hx j
  refine ⟨conjugate π A hg d,fun k hk => ?_⟩
  obtain ⟨l,hl⟩ := m.transport h g k
  have eq : blocks E (coordinate π e A) l = blocks E (coordinate π e A) j := by
    ext t
    rw [block_iff,block_iff,← hl,← hj]
    exact ((block_iff π e A E k (conjugate π A hg t)).symm.trans
      ((SetLike.ext_iff.mp hk _).trans (block_iff π e A E i (conjugate π A hg t))))
  apply (linked_test π e A E k _ _).mpr
  have hc := (hl (d.val*x⁻¹)).mpr ((linked_test π e A E l d x).mp (hd l eq))
  rw [map_mul (MulAut.conjNormal g),map_inv (MulAut.conjNormal g)] at hc
  exact hc

end GI.Abelian.Preliminary.Direct
