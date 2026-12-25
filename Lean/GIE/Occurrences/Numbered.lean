module

public import GIE.Occurrences.Kernel
public import GIE.Candidates.Base

@[expose] public section

/-! # Rank-preserving lifts of subgroup generators and the final multiplier -/

noncomputable section
namespace GIE.Occurrences

open GIE.Closure Equiv

variable {n m : ℕ} {X Y Z : Type} {f : Fin n → X} {g : Fin m → Y}

open GI GI.FiniteAlgebra.Transport

variable {g : Fin n → X} {H : Type} [Group H]

structure Family (f : Fin n → X) (g : Fin n → X) (π : H →* Perm X) where
  z : GeneratorCoset H
  ok : ∀ p ∈ z.solutions, Same f g (π p)

namespace Family

variable {π : H →* Perm X} (a : Family f g π)

abbrev K := listGroup a.z.generators

def act : a.K →* Perm X := π.comp a.K.subtype

theorem based : Same f g (π a.z.rep) := a.ok _ (mem_rightSet_self ..)

theorem each (p : a.K) : Same f f (a.act p) := by
  have k := a.ok (p.val*a.z.rep) (by
    rw [GeneratorCoset.solutions,mem_rightSet,mul_inv_cancel_right]
    exact p.property)
  intro x
  obtain ⟨y,rfl⟩ := (π a.z.rep).surjective x
  rw [map_mul] at k
  exact (k y).trans (a.based y).symm

def numbered : a.K →* Maps n where
  toFun p := (a.each p).lift
  map_one' := by
    apply Equiv.ext
    intro i
    refine unique (f := f) ?_ ((a.each 1).position i)
    rw [(a.each 1).value,map_one,Perm.one_apply,Perm.one_apply]
  map_mul' p q := by
    apply Equiv.ext
    intro i
    change (a.each (p*q)).lift i = (a.each p).lift ((a.each q).lift i)
    apply unique (f := f)
    · rw [(a.each (p*q)).value,(a.each p).value,(a.each q).value,map_mul,Perm.mul_apply]
    · rw [Same.position,Same.position,Same.position]

def rep : Maps n := a.based.lift

def lifts : List (Maps n) := (asMembers _ a.z.generators rfl).map a.numbered

theorem value (p : a.K) (i : Fin n) : f (a.numbered p i) = π p.val (f i) :=
  (a.each p).value i

theorem mark_fixed (t : ℕ) (p : a.K) (i : Fin n) :
    mark f t (a.numbered p i) = mark f t i :=
  (a.each p).label t i

theorem generated : listGroup a.lifts = a.numbered.range := by
  rw [lifts,listGroup_map,asMembers_generated,Subgroup.map_top]

theorem up (p : H) (hp : p ∈ a.z.solutions) :
    ∃ u ∈ listGroup a.lifts, ∀ i, f ((u*a.rep) i) = π p (g i) := by
  let k : a.K := ⟨p*a.z.rep⁻¹,hp⟩
  refine ⟨a.numbered k,by rw [a.generated]; exact ⟨k,rfl⟩,fun i => ?_⟩
  rw [Perm.mul_apply,a.value,rep,a.based.value,← Perm.mul_apply,← map_mul]
  simp [k]

end Family

end GIE.Occurrences
