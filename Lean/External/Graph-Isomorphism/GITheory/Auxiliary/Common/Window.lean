module

public import GITheory.Auxiliary.Common.Target

@[expose] public section

/-!
# A proper right stabilizer of a subspace

The subspace can be the preimage of a left ideal in a quotient.
All calculations take place in the original common algebra. Only
the right stability condition is needed for strictness.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {M : Type*} [Ring M] [Algebra F M]

namespace Window

variable (C : Subalgebra F M) (L N : Submodule F M)

def move (p : Mˣ) := L.map (LinearMap.mulRight F p.val)

theorem mem (p : Mˣ) (z : M) : z ∈ move L p ↔ ∃ a ∈ L, a*p.val = z := by
  rw [move,Submodule.mem_map]
  rfl

theorem mul (p q : Mˣ) : move L (p*q) = move (move L p) q := by
  rw [move,move,move,← Submodule.map_comp]
  exact congrArg (fun f : M →ₗ[F] M => L.map f) (LinearMap.ext fun _ => (mul_assoc _ _ _).symm)

theorem one : move L 1 = L := by
  ext z
  simp [mem]

theorem criterion (p : Mˣ) : move L p ≤ L ↔ p.val ∈ preserving M L := by
  constructor
  · exact fun h a ha => h ((mem _ _ _).mpr ⟨a,ha,rfl⟩)
  · intro h z hz
    obtain ⟨a,ha,rfl⟩ := (mem _ _ _).mp hz
    exact h _ ha

def stabilizer := C ⊓ preserving M L

theorem le : stabilizer C L ≤ C := inf_le_left

theorem proper (h : ¬ C ≤ preserving M L) : stabilizer C L < C :=
  lt_of_le_not_ge (le _ _) (fun e => h (e.trans inf_le_right))

variable [Finite M]

theorem equal (p : Mˣ) : move L p = L ↔ p.val ∈ preserving M L := by
  refine ⟨fun h => (criterion _ _).mp h.le,fun h => le_antisymm ((criterion _ _).mpr h) ?_⟩
  intro z hz
  apply (mem _ _ _).mpr
  exact ⟨_,(inverse_mem (preserving M L) (t := p) h) z hz,by
    change z * (p⁻¹).val * p.val = z
    rw [mul_assoc,Units.inv_mul,mul_one]⟩

theorem translate {p d : Mˣ} (hp : p.val ∈ C) (hd : d.val ∈ C) (he : move L d = N) :
    move L p = N ↔ (p*d⁻¹).val ∈ stabilizer C L := by
  have hm : (p*d⁻¹).val ∈ C := C.mul_mem hp (inverse_mem C hd)
  change _ ↔ (p*d⁻¹).val ∈ C ∧ (p*d⁻¹).val ∈ preserving M L
  rw [and_iff_right hm,← equal,mul]
  constructor
  · intro h
    rw [h,← he,← mul,mul_inv_cancel,one]
  · intro h
    have h₁ := congrArg (fun U => move U d) h
    simpa only [← mul,inv_mul_cancel_right,he] using h₁

end Window

end GI.Auxiliary.Common
