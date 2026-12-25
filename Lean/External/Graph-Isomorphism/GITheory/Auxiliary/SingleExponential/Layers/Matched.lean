module

public import GITheory.Auxiliary.Radical.Affine

@[expose] public section

/-!
# Descent of matched lifts to the faithful permutation group

A section need not preserve products. Constancy of the valid motions
on a fibre gives the product and inverse laws directly. In particular
the kernel is exactly the old internal group even if the chosen lift
of the identity is not the identity.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.Radical.Layer.Lifts

variable {F M G K : Type*} [Field F] [Ring M] [Algebra F M] [Group G] [Group K]
    {L : Layer F M} (S : L.Lifts G) (π : G →* K) (s : K → G)
    (hs : ∀ a, π (s a) = a)
    (agree : ∀ a b, π a = π b → ∀ v, S.valid a v ↔ S.valid b v)

def descend : L.Lifts K where
  valid a := S.valid (s a)
  mul {a b v w} h k :=
    (agree (s a*s b) (s (a*b)) (by rw [map_mul,hs,hs,hs]) _).mp (S.mul h k)
  inv {a v} h :=
    (agree (s a)⁻¹ (s a⁻¹) (by rw [map_inv,hs,hs]) _).mp (S.inv h)
  kernel v := (agree (s 1) 1 (by rw [hs,map_one]) v).trans (S.kernel v)
  choose a := S.choose (s a)
  full a := S.full (s a)

theorem descends (a : G) (v : L.motions) :
    (S.descend π s hs agree).valid (π a) v ↔ S.valid a v := agree _ _ (hs _) _

theorem descend_exact (t : L.Target) (a : G) :
    (S.descend π s hs agree).exact t (π a) ↔ S.exact t a := by
  simp only [exact,S.descends π s hs agree]

end GI.Auxiliary.Radical.Layer.Lifts
