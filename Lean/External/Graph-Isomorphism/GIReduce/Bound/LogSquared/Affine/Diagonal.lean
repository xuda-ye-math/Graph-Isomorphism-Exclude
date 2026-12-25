module

public import GIReduce.Bound.LogSquared.Affine.Matrix

@[expose] public section

/-!
# Independent matching and a single diagonal constraint

The allowed set lives in a numbered wreath product. A failed matching
is already a negative answer, even before imposing the diagonal.
-/

set_option autoImplicit false
namespace GI.LogSquared.Affine
open GI.Vector.Affine GI.FiniteAlgebra Subgroup
variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}

namespace Rows
variable (R : Rows w m)
open GI.FiniteAlgebra.Transport Equiv
variable (L : ∀ v u, LinearAnswer N v u)

def width (m : ℕ) := m + m*m

def encode (m : ℕ) : Wreath (Perm (Fin m)) (Fin m) →* Perm (Fin (width m)) :=
  Wreath.numbered m (MonoidHom.id _)

theorem injective (m : ℕ) : Function.Injective (encode m) :=
  Wreath.numbered_injective _ _ Function.injective_id

def diagonal := (encode m).comp R.induce

def allowed : Option (GeneratorCoset (Perm (Fin (width m)))) :=
  match h : (R.grid L).find with
  | none => none
  | some _ => some (((R.grid L).success h).coset.project (encode m))

theorem exact (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) :
    R.diagonal ⁻¹' answers (R.allowed L) = x.solutions := by
  ext g
  rw [Set.mem_preimage,allowed]
  split
  next h =>
    refine iff_of_false id fun hg => ?_
    have he := (R.joint L hs hn g).mpr hg
    exact (R.grid L).failure (R.rectangle L) h (R.induce g).outer⁻¹ (fun j => ⟨_,he j⟩)
  next h =>
    change R.diagonal g ∈ (((R.grid L).success h).coset.project (encode m)).solutions ↔ _
    rw [GeneratorCoset.project_correct,diagonal,MonoidHom.comp_apply,(injective m).mem_set_image]
    exact (((R.grid L).success h).coset_iff (R.rectangle L) _).trans (R.joint L hs hn g)

include R in
theorem two : 2 ≤ width m := by
  obtain ⟨i,_⟩ := R.visible
  have hi := i.isLt
  have hp := Nat.mul_pos (by omega : 0 < m) (by omega : 0 < m)
  unfold width
  omega

end Rows
end GI.LogSquared.Affine
