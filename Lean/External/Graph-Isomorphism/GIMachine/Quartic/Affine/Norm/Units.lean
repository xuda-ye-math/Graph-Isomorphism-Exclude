module

public import GIMachine.Quartic.Affine.Norm.Interface
public import GIMachine.Quartic.Affine.Nonunit.Find
public import GIMachine.Quartic.Affine.Twisted.Power
public import GIMachine.Quartic.Binary.Group

@[expose] public section

/-!
# The unit group on visible field coordinates

The unit is represented by the row of its value, with no inverse
table on the tape. Inversion uses the linear solve for multiplication
in the given basis. Equality uses the separating coordinate probes.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open Module GI.FiniteAlgebra Formula Elimination First.Image
open First.Quartic.Inflation.Solvable.Multiplicative

def unitWord {p e : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra (ZMod p) L]
    (b : Basis (Fin e) (ZMod p) L) (x : Lˣ) :=
  row (Coordinates.fromBasis b).tests (x : L)

namespace Visible

variable {α : Type} {Γ : Context α} {p e : α → ℕ} [∀ a, Fact (p a).Prime]
    {L : α → Type} [∀ a, Field (L a)] [∀ a, Algebra (ZMod (p a)) (L a)]
    {b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)} (h : Visible Γ b)

include h

theorem unitData : Data Γ (fun a => (L a)ˣ) (fun a => unitWord (b a)) := by
  refine ⟨⟨_,(h.width.add (Num.const _ 1)).add (h.width.mul h.prime),?_⟩,h.one,?_,?_⟩
  · exact fun a x => Coeff.vector_length (Coordinates.fromBasis (b a)).tests
      (fun c => c (x : L a))
  · intro β Δ f inc x y hx hy
    exact h.product inc (fun z => (x z : L (f z))) (fun z => (y z : L (f z))) hx hy
  intro β Δ f inc x y hx hy
  let d := fun z => Coordinates.fromBasis (b (f z))
  apply (is_zero d (fun z => (x z : L (f z)) - (y z : L (f z)))
    (sub_row (h.prime.weaken inc) hx hy)).congr
  intro z
  rw [sub_eq_zero,Units.val_inj]

theorem unitInverse : Inversion Γ (fun a => (L a)ˣ) (fun a => unitWord (b a)) := by
  intro β Δ f inc x hx
  apply ((h.weaken inc).inverse (fun z => (x z : L (f z))) hx).congr
  intro z
  exact congrArg (row (Coordinates.fromBasis (b (f z))).tests)
    (Units.val_inv_eq_inv_val (x z)).symm

theorem asUnit [∀ a, DecidableEq (L a)] (x : ∀ a, L a)
    (hx : Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (x a))) :
    Word Γ (fun a => unitWord (b a) (FiniteAlgebra.asUnit (x a))) := by
  have hz := is_zero (fun a => Coordinates.fromBasis (b a)) x hx
  apply (Word.iteEq hz (Num.const _ 1) h.one hx).congr
  intro a
  by_cases he : x a = 0 <;> simp [unitWord,FiniteAlgebra.asUnit,he,bit]

end Visible
end GI.RAM.Quartic.Nonunit
