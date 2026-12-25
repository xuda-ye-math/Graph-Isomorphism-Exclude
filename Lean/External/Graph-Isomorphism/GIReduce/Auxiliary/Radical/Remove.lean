module

public import GITheory.Auxiliary.Radical.Correct
public import GIReduce.Auxiliary.Radical.Shift

@[expose] public section

/-!
# Computing a correcting pair over the identity

Linear elimination finds a thin pair whose difference is the discrepancy
modulo the next power. The inverse matrices are computed by two more
linear solves.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

open GI.Position.Batches GI.Auxiliary.Common

namespace Layer

variable (L : Layer F M)
variable [DecidableEq F] {p k n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F M)

variable {j : ℕ} (r : Basis (Fin j) F L.matched)

def thinBasis : IndexedBasis F L.thin :=
  explicitBasis r _ _ (L.thin_span d b r)

theorem thin_size : (L.thinBasis d b r).1 ≤ j := explicitBasis_length _ _ _ _

def nextBasis : IndexedBasis F (M ⧸ L.K) :=
  Computed.basis b _ (Lists.power_span b d (L.index+1))

theorem next_size : (L.nextBasis d b).1 ≤ n := Computed.limit b _ (Lists.power_span b d _)

def classes := Space.basis (L.upper d b).2 _ (L.lower_span d b)

def reduce := L.lowerSpace.mkQ

def corrections : L.thin →ₗ[F] (L.U ⧸ L.lowerSpace) := L.reduce.comp (L.diff.comp L.thin.subtype)

variable (g : L.motions) (x : L.U)

omit [DecidableEq F] in
theorem correction_iff (t : L.thin) :
    L.corrections t = L.reduce (x-L.defect g) ↔ L.defect g + L.diff t.val - x ∈ L.lowerSpace := by
  change L.lowerSpace.mkQ (L.diff t.val) = L.lowerSpace.mkQ (x-L.defect g) ↔ _
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq,
    show L.diff t.val - (x-L.defect g) = L.defect g + L.diff t.val - x by abel]

def solution {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    (a : IndexedBasis F X) (c : IndexedBasis F Y) (f : X →ₗ[F] Y) (y : Y) : X :=
  ((Coordinates.fromBasis a.2).solve (Coordinates.fromBasis c.2) f y).getD 0

theorem solution_eq {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    (a : IndexedBasis F X) (c : IndexedBasis F Y) (f : X →ₗ[F] Y) (y : Y) (h : ∃ x, f x = y) :
    f (solution a c f y) = y := Coordinates.solve_getD _ _ _ _ h

def fix : L.thin := solution (L.thinBasis d b r) (L.classes d b)
  L.corrections (L.reduce (x-L.defect g))

theorem fix_correct (h : L.offset g = L.cls x) :
    L.defect g + L.diff (L.fix d b r g x).val - x ∈ L.lowerSpace := by
  rw [← L.correction_iff]
  refine solution_eq (L.thinBasis d b r) (L.classes d b)
    L.corrections (L.reduce (x-L.defect g)) ?_
  obtain ⟨t,ht,he⟩ := (L.hit_iff _ _).mp h
  exact ⟨⟨t,ht⟩,(L.correction_iff g x ⟨t,ht⟩).mpr he⟩

variable [Finite M]

def construct (t : L.thin) : L.Translation t.val :=
  L.translation t.property (withInverse b _ (L.units t.property).1)
    (withInverse b _ (L.units t.property).2) rfl rfl

def remove := (L.construct b (L.fix d b r g x)).move

theorem remove_correct (h : L.offset g = L.cls x) :
    let t := L.remove d b r g x
    L.internal t ∧ L.image t = 1 ∧ L.defect (g*t) - x ∈ L.lowerSpace :=
  let z := L.construct b (L.fix d b r g x)
  ⟨z.kernel,z.image,L.corrected g x (L.fix_correct d b r g x h) z⟩

end Layer

end GI.Auxiliary.Radical
