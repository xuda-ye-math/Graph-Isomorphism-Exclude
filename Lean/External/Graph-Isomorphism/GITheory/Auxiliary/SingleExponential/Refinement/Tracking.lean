module

public import GITheory.Auxiliary.SingleExponential.Refinement.Reader
public import GITheory.Auxiliary.Common.Window

@[expose] public section

/-!
# Tracking both corrections by a single residue

For an original solution both of its matrix images, after their
respective translations, determine the same unit in the original
residue ring. Consequently a proper obstruction on either side
gives a cut. The two coefficient algebras may shrink independently.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.SingleExponential.Refinement

open Module GI.FiniteAlgebra GI.Auxiliary.Residue GI.Auxiliary.Projection
open GI.Auxiliary.SingleExponential.Components

variable {F G O W : Type*} [Field F] [Group G] [Ring O] [Algebra F O]
    [Ring W] [Algebra F W]

variable {P R : Family F G O} {x y : O}

structure Offset (P : Family F G O) (W : Type*) [Ring W] [Algebra F W] where
  map : Reader P W
  factor : Wˣ

namespace Offset

variable [Finite O] (d : Offset P W)

def value {a : G} {p : Oˣ} (hp : P.allows a p) := d.map.unit hp * d.factor

variable {s t : G → Oˣ → Prop} (v : Side P s t)

def update : Offset v.next W where
  map := d.map.restrict v.lt.le v.restrict
  factor := d.map.unit v.one * d.factor

theorem value_update {a : G} {p : Oˣ} (h : v.next.allows a p) :
    (d.update v).value h =
      d.value ((P.right v.one).mpr (v.restrict _ _ h)) := by
  apply Units.ext
  change d.map.read p.val * (d.map.read v.shift.val * d.factor.val) =
    d.map.read (p.val * v.shift.val) * d.factor.val
  rw [(d.map.mul (d.map.allowed _ _ (v.restrict _ _ h)) (d.map.allowed _ _ v.one)).2,mul_assoc]

theorem retains {a : G} {p : Oˣ} (h : P.allows a p) (e : v.next.allows a (p*v.shift⁻¹)) :
    (d.update v).value e = d.value h := by
  rw [value_update]
  apply Units.ext
  change d.map.read (p*v.shift⁻¹*v.shift).val * d.factor.val =
    d.map.read p.val * d.factor.val
  rw [inv_mul_cancel_right]

open GI.Auxiliary.Common.Window

theorem force {L : Submodule F W}
    (req : ∀ p : Wˣ, Normalizes d.map.algebra.range p → move L p = L)
    {a : G} {p : Oˣ} (h : P.allows a p) : move L (d.value h) = move L d.factor := by
  rw [value,mul,req _ (d.map.normal h)]

end Offset

variable [Finite O] {Z : Set Wˣ}

structure Tracking (P R : Family F G O) (x y : O) (Z : Set Wˣ) where
  right : Offset P W
  left : Offset R W
  covers : ∀ z ∈ Z, ∃ a p r, ∃ h : Pass P R x y a p r,
    right.value h.right = z ∧ left.value h.left = z

namespace Tracking

variable (b : Tracking P R x y Z)

def onRight (v : Right P R x y) : Tracking v.next R x (y*(v.shift⁻¹).val) Z where
  right := b.right.update v
  left := b.left
  covers z hz := by
    obtain ⟨a,p,r,h,hp,hr⟩ := b.covers z hz
    have hv := (v.right_pass a (p*v.shift⁻¹) r).mpr (by rwa [inv_mul_cancel_right])
    exact ⟨_,_,_,hv,(b.right.retains v h.right hv.right).trans hp,hr⟩

def onLeft (v : Left P R x y) : Tracking P v.next x (v.shift.val*y) Z where
  right := b.right
  left := b.left.update v
  covers z hz := by
    obtain ⟨a,p,r,h,hp,hr⟩ := b.covers z hz
    have hv := (v.left_pass a p (r*v.shift⁻¹)).mpr (by rwa [inv_mul_cancel_right])
    exact ⟨_,_,_,hv,hp,(b.left.retains v h.left hv.left).trans hr⟩

end Tracking

end GI.Auxiliary.SingleExponential.Refinement
