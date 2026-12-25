module

public import GITheory.Auxiliary.Radical.Regular

@[expose] public section

/-!
# The residue algebra acts on the quotient

A section of the surjection onto the residue image needs no compatibility
with multiplication or addition. Each operation is independent of the
chosen representatives.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable (L : Layer F M)

structure Section where
  lift : L.base → L.matched
  projects : ∀ c, L.read (lift c) = c

namespace Section

variable {L} (s : L.Section)

theorem fst (c : L.base) : bar F (s.lift c).val.1 = c.val :=
  congrArg Subtype.val (s.projects c)

theorem snd (c : L.base) : bar F (s.lift c).val.2 = c.val :=
  (L.proj_snd _).symm.trans (congrArg Subtype.val (s.projects c))

def left : L.base →ₐ[F] End F L.V where
  toFun c := L.onLeft (s.lift c)
  map_one' := by
    have e := L.onLeft_eq (r := s.lift 1) (t := algebraMap F L.matched 1)
      (by rw [s.projects,map_one,map_one])
    rw [L.scalar_left,one_smul] at e
    exact e
  map_zero' := by
    have e := L.onLeft_eq (r := s.lift 0) (t := algebraMap F L.matched 0)
      (by rw [s.projects,map_zero,map_zero])
    rw [L.scalar_left,zero_smul] at e
    exact e
  map_mul' a b := (L.onLeft_eq (t := s.lift a * s.lift b)
    (by rw [s.projects,map_mul,s.projects,s.projects])).trans (L.onLeft_mul _ _)
  map_add' a b := (L.onLeft_eq (t := s.lift a + s.lift b)
    (by rw [s.projects,map_add,s.projects,s.projects])).trans (L.onLeft_add _ _)
  commutes' t := by
    rw [Algebra.algebraMap_eq_smul_one (A := End F L.V),← L.scalar_left]
    exact L.onLeft_eq (by rw [s.projects,L.read.commutes])

def right : (L.base)ᵐᵒᵖ →ₐ[F] End F L.V where
  toFun c := L.onRight (s.lift c.unop)
  map_one' := by
    have e := L.onRight_eq (r := s.lift 1) (t := algebraMap F L.matched 1)
      (by rw [s.projects,map_one,map_one])
    rw [L.scalar_right,one_smul] at e
    exact e
  map_zero' := by
    have e := L.onRight_eq (r := s.lift 0) (t := algebraMap F L.matched 0)
      (by rw [s.projects,map_zero,map_zero])
    rw [L.scalar_right,zero_smul] at e
    exact e
  map_mul' a b := (L.onRight_eq (t := s.lift b.unop * s.lift a.unop)
    (by rw [s.projects,map_mul,s.projects,s.projects,unop_mul])).trans (L.onRight_mul _ _)
  map_add' a b := (L.onRight_eq (t := s.lift a.unop + s.lift b.unop)
    (by rw [s.projects,map_add,s.projects,s.projects,unop_add])).trans (L.onRight_add _ _)
  commutes' t := by
    rw [Algebra.algebraMap_eq_smul_one (A := End F L.V),← L.scalar_right]
    exact L.onRight_eq (by rw [s.projects,L.read.commutes]; rfl)

def actions : Actions F L.base L.base L.V where
  left := s.left
  right := s.right
  commute c d x := L.mixed (s.lift c) (s.lift d) x

theorem left_read (r : L.matched) : s.actions.left (L.read r) = L.onLeft r :=
  L.onLeft_eq (s.projects _)

theorem post_read (r : L.matched) : s.actions.post (L.read r) = L.onRight r :=
  L.onRight_eq (s.projects _)

end Section

end Layer

end GI.Auxiliary.Radical
