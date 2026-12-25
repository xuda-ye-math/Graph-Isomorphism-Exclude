module

public import Isomorphism.LogSquared.QuotientRAM.Sift

@[expose] public section

/-! # Simultaneous projection to one or two direct factors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

namespace Piece

variable {c} (P : Piece c)

abbrev Base := P.job.seed.T

def coordinates : P.sectionImage ≃* (P.Index → P.Base) := P.system.read

/-- Equal indices request one projection. Distinct indices request
the two-factor projection with the same source element in both slots. -/
def mask (i j : P.Index) : (P.Index → P.Base) →* (P.Index → P.Base) where
  toFun v k := if k = i ∨ k = j then v k else 1
  map_one' := by ext k; simp
  map_mul' v w := by
    funext k
    by_cases h : k = i ∨ k = j <;> simp [h]

def keep (i j : P.Index) : P.sectionImage →* P.sectionImage :=
  P.coordinates.symm.toMonoidHom.comp ((P.mask i j).comp P.coordinates.toMonoidHom)

theorem keeps (i j k : P.Index) (g : P.sectionImage) :
    P.coordinates (P.keep i j g) k = if k = i ∨ k = j then P.coordinates g k else 1 := by
  change P.coordinates (P.coordinates.symm (P.mask i j (P.coordinates g))) k = _
  rw [P.coordinates.apply_symm_apply]
  rfl

def liftPair (i j : P.Index) (g : P.group) : P.group :=
  if i = j then P.select g i else P.select g i * P.select g j

theorem cut (i j : P.Index) (g : P.group) :
    P.projection (P.liftPair i j g) = P.keep i j (P.projection g) := by
  apply P.coordinates.injective
  funext k
  rw [P.keeps]
  by_cases h : i = j
  · rw [liftPair,ite_eq_left h,P.projected]
    simp only [h,or_self]
    refine (P.single j k (P.projection g)).trans ?_
    by_cases e : k = j
    · subst k
      rfl
    simp only [e,ite_false]
  rw [liftPair,ite_eq_right h,map_mul,P.projected,P.projected,map_mul,Pi.mul_apply]
  have hi := P.single i k (P.projection g)
  have hj := P.single j k (P.projection g)
  change P.coordinates _ k = _ at hi hj
  rw [hi,hj]
  by_cases e : k = i
  · subst k
    simp [h,coordinates]
    rfl
  by_cases a : k = j
  · subst k
    simp [e,coordinates]
    rfl
  simp [e,a]

end Piece

end GI.LogSquared.QuotientChief
end
