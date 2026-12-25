module

public import GIReduce.Bound.LogSquared.Affine.Marker
public import GIReduce.Vector.Affine.Assembly.Support

@[expose] public section

/-!
# Bounding the whole conjugation orbit

Over each reached factor all possible images of the marker come
from automorphisms of a single simple group. The dimension pays
for the number of factors, with no dependence on the cover size.
-/

set_option autoImplicit false
namespace GI.LogSquared.Affine
open GI.Vector.Affine GI.FiniteAlgebra Subgroup
variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}
open GI.Tables.Fixed
namespace Marker
variable [DecidableEq P] {i : w.Index} (z : Marker w i)

abbrev element := w.projection i z.lift

def moves (w : x.Seed) :=
  (Recognition.conjugate (N.G ⧸ w.B)).comap w.q

def image (g : N.G) := (moves w).act z.element.val g

def slot (v : w.Index × ShortClass.orbit z.element) :=
  (moves w).act v.2.val.val (w.send i v.1)

theorem covered : Set.range z.image ⊆ Set.range z.slot := by
  rintro _ ⟨g,rfl⟩
  let j := w.labels.act i g
  let h : w.labels.stabilizer i := ⟨g*(w.send i j)⁻¹,by
    rw [w.labels.mem_stabilizer,w.labels.act_mul]
    exact (w.labels.act_eq_iff _ _ _).mp (w.send_spec i j)⟩
  let u := w.conjugation i h⁻¹
  have he : (u z.element).val = (moves w).act z.element.val h.val := by
    change w.q h.val⁻¹ * z.element.val * (w.q h.val⁻¹)⁻¹ =
      (w.q h.val)⁻¹ * z.element.val * w.q h.val
    rw [map_inv,inv_inv]
  refine ⟨(j,⟨u z.element,u,rfl⟩),?_⟩
  change (moves w).act (u z.element).val (w.send i j) = _
  rw [he,← RightAction.act_mul,show h.val * w.send i j = g from inv_mul_cancel_right _ _]
  rfl

theorem size :
    (Set.range z.image).ncard ≤ w.points.length * d ^ ShortClass.degreePower := by
  have ht := (Set.ncard_image_le (f := z.slot) Set.finite_univ)
  rw [Set.ncard_univ,Nat.card_prod,Nat.card_coe_set_eq,Nat.card_congr w.index,Nat.card_fin] at ht
  exact (Set.ncard_le_ncard z.covered).trans (by
    rw [← Set.image_univ]
    exact ht.trans (Nat.mul_le_mul_left _ z.short))

end Marker
end GI.LogSquared.Affine
