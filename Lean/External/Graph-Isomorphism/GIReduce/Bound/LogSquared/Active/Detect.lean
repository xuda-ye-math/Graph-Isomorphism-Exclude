module

public import GIReduce.Bound.LogSquared.Active.Letters
public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Wreath

@[expose] public section

/-!
# The shortened action detects every nontrivial conjugation
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine.Marker
open GI.Vector.Affine GI.FiniteAlgebra Subgroup GI.Sift
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}
    {i : w.Index} (z : Marker w i)
attribute [local instance] imageDec

def tests := z.letters.action.toPerm

theorem inner_mem (t : w.image i) : MulAut.conj t z.element ∈ z.letters.points := by
  obtain ⟨g,rfl⟩ := w.projection_onto i t
  let a : w.labels.stabilizer i := ⟨g.val,w.upper_fixes _ (w.upper_le i g.property)⟩
  have h := z.mem a⁻¹
  change w.conjugation i (a⁻¹)⁻¹ z.element ∈ _ at h
  rw [inv_inv] at h
  exact h

theorem tests_kernel : z.tests.ker = (w.conjugation i).ker := by
  ext g
  rw [tests,RightAction.ker_iff_fixed,MonoidHom.mem_ker]
  constructor
  · intro hg
    suffices h : w.conjugation i g⁻¹ = 1 by simpa using h
    apply MulEquiv.ext
    apply Marks.rigid _ z.nontrivial
    intro t
    obtain ⟨a,ha⟩ := List.get_of_mem (z.inner_mem t)
    have he := z.letters.equivariant a g
    rw [hg] at he
    change z.letters.atRow a = w.conjugation i g⁻¹ (z.letters.atRow a) at he
    change z.letters.atRow a = _ at ha
    rwa [ha,eq_comm] at he
  intro h a
  apply z.letters.injective
  rw [z.letters.equivariant]
  change w.conjugation i g⁻¹ _ = _
  rw [map_inv,h,inv_one]
  rfl

end GI.LogSquared.Affine.Marker
end
