module

public import GIReduce.Vector.Affine.Principal.Conjugation

@[expose] public section

/-!
# Lifting inner automorphisms independently

A lift of a single factor is carried to one coordinate by conjugation
along the chosen label route. All other coordinates are trivial.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)

variable [DecidableEq P] (i j : w.Index)

theorem transport_factor (g : N.G) :
    w.send i j * g * (w.send i j)⁻¹ ∈ w.lift i ↔ g ∈ w.lift j := by
  rw [w.moves i (w.send i j),w.send_spec]
  simp [mul_assoc]

def readFactor : w.lift j →* w.image i :=
  (w.q.comp ((MulAut.conj (w.send i j)).toMonoidHom.comp (w.lift j).subtype)).codRestrict _
    (fun g => (w.transport_factor i j g.val).mpr g.property)

theorem readFactor_onto : Function.Surjective (w.readFactor i j) := by
  intro a
  obtain ⟨g,hg⟩ := w.projection_onto i a
  let y := (w.send i j)⁻¹ * g.val * w.send i j
  have he : w.send i j * y * (w.send i j)⁻¹ = g.val := by simp [y,mul_assoc]
  have hy := (w.transport_factor i j y).mp (he.symm ▸ g.property)
  refine ⟨⟨y,hy⟩,?_⟩
  apply Subtype.ext
  exact (congrArg w.q he).trans (congrArg Subtype.val hg)

theorem readFactor_conj (g : w.lift j) :
    w.conjugation i (w.route i j g.val) = MulAut.conj (w.readFactor i j g) := by
  have he : w.q (w.route i j g.val).val = (w.readFactor i j g).val := by
    change w.q (w.send i j * g.val * (w.send i (w.labels.act j g.val))⁻¹) = _
    rw [w.upper_fixes j (w.upper_le j g.property)]
    rfl
  apply MulEquiv.ext
  intro a
  apply Subtype.ext
  change w.q (w.route i j g.val).val * a.val * (w.q (w.route i j g.val).val)⁻¹ =
    (w.readFactor i j g).val * a.val * (w.readFactor i j g).val⁻¹
  rw [he]

variable {L : Type} [Group L] (f : MulAut (w.image i) →* L)

theorem coordinates_single (g : w.lift j) :
    w.coordinates i f g.val =
      Wreath.singleMap L _ (w.index j) (f (MulAut.conj (w.readFactor i j g))) := by
  refine Wreath.ext (funext fun k => ?_) (w.upper_outer i f (w.upper_le j g.property))
  obtain ⟨k,rfl⟩ := w.index.surjective k
  change _ = Pi.mulSingle (M := fun _ => L) (w.index j) (f (MulAut.conj (w.readFactor i j g))) (w.index k)
  by_cases h : j = k
  · subst k
    rw [Pi.mulSingle_eq_same]
    change f (w.conjugation i (w.route i (w.index.symm (w.index j)) g.val)) = _
    rw [w.index.symm_apply_apply,w.readFactor_conj]
  · rw [Pi.mulSingle_eq_of_ne (w.index.injective.ne (Ne.symm h))]
    exact w.upper_partial i f j k g.property h

end GI.Vector.Affine.Job.Seed
