module

public import GIReduce.LogSquared.Positions.BlockDiscrepancy

@[expose] public section

/-!
# The center stabilizer acts projectively on the multiplicity space
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Module Matrix
variable {K : Type} [Field K] {c e : ℕ}
open GI.FiniteAlgebra
variable {G : Type} [Group G]

structure Twisted (K G : Type) [Field K] [Group G] (c e : ℕ) where
  act : G → MatrixLift K c e
  twist : G → (Arrays K e e ≃+* Arrays K e e)
  scalars : ∀ g a, twist g (scalar (Fin e) a) = scalar (Fin e) a
  transported : ∀ g M A, act g (M*A) = act g M * twist g A
  product : ∀ g h, ∃ B : Arrays K e e, ∀ M, act (g*h) M = act h (act g M) * B

namespace Twisted
variable (T : Twisted K G c e)

structure Correction where
  unit : G → (Arrays K e e)ˣ
  ok : ∀ g, intertwines ((T.act g).trans (postUnit (unit g)))

theorem exists_correction (i : Fin e) : Nonempty T.Correction := by
  choose u hu using fun g => correction i (T.act g) (T.twist g) (T.transported g) (T.scalars g)
  exact ⟨u,hu⟩

variable {T} (C : T.Correction) (i : Fin e)

def adjusted (g : G) := (T.act g).trans (postUnit (C.unit g))

theorem adjusted_mul (g h : G) : ∃ B : Arrays K e e,
    ∀ M, adjusted C (g*h) M = adjusted C h (adjusted C g M) * B := by
  obtain ⟨B,hB⟩ := T.product g h
  let u := C.unit h * C.unit g
  refine ⟨(↑u⁻¹ : Arrays K e e) * (B * (C.unit (g*h)).val),fun M => ?_⟩
  have he : adjusted C h (adjusted C g M) = T.act h (T.act g M) * u.val := by
    change adjusted C h (T.act g M * (C.unit g).val) = _
    rw [adjusted,C.ok h]
    exact Matrix.mul_assoc (T.act h (T.act g M)) (C.unit h).val (C.unit g).val
  rw [he,Matrix.mul_assoc,← Matrix.mul_assoc u.val,Units.mul_inv,Matrix.one_mul]
  change T.act (g*h) M * _ = _
  rw [hB]
  exact Matrix.mul_assoc _ _ _

def projective : ProjectiveRight K G (Fin c → K) where
  act g := multiplicity (C.ok g) i
  act_mul g h := by
    obtain ⟨B,hB⟩ := adjusted_mul C g h
    obtain ⟨a,ha⟩ := scalar_discrepancy (C.ok (g*h)) i (composite (C.ok g) (C.ok h)) B hB
    exact ⟨a,fun v => (ha v).trans (by rw [composite_column])⟩

end Twisted

end Blocks

end Mixed
end GI.LogSquared.Positions
end

