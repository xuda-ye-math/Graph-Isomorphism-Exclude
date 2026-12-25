module

public import GIReduce.Bound.LogSquared.Central.Projection

@[expose] public section

/-!
# Correlating the projected answers

The string call intersects the wreath product assignment with the
actual group image. Once the complete intersection is pulled back,
the upper and lower inclusions justify the digit procedure.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Affine.Frame
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}

namespace Clamp
open GI.FiniteAlgebra.Transport Equiv
variable [DecidableEq P] (C : Compact N r) (v w : N.V)
    (M : C.val.last.Grid) (hm : C.val.last.GoodGrid v w M)

def allowed : Option (GeneratorCoset (Perm (Fin C.val.width))) :=
  match he : (projected C M).find with
  | none => none
  | some _ => some (((projected C M).success he).coset.project C.val.encode)

include hm in
theorem preimage : C.val.action ⁻¹' answers (allowed C M) = candidates C M := by
  ext g
  have hr := rectangle C v w M hm
  rw [Set.mem_preimage,allowed]
  split
  next he =>
    refine iff_of_false id fun hg => ?_
    exact (projected C M).failure hr he (C.val.induce g).outer⁻¹ (fun j => ⟨_,hg j⟩)
  next he =>
    let z := (projected C M).success he
    change C.val.action g ∈ (z.coset.project C.val.encode).solutions ↔ _
    rw [GeneratorCoset.project_correct,Chain.action,MonoidHom.comp_apply,
      C.val.injective.mem_set_image,z.coset_iff hr]
    rfl

variable (B : Cyclic.Block)

def pull := N.solve C.val.action (engine B) (allowed C M)

include hm in
theorem pull_exact : answers (pull C M B).1 = candidates C M :=
  (N.solve_exact C.val.action (engine B) _).trans (preimage C v w M hm)

def refineGrid (hs : N.action.Simple) : LinearAnswer N v w :=
  let z := pull C M B
  let he := pull_exact C v w M hm B
  let y := adjust C.val v w (engine B) hs z.1 ((lower C v w M hm hs).trans he.ge)
    (he.le.trans (upper C v w M hm))
  ⟨y.answer,y.exact,z.2+y.charge⟩

variable {s : ℕ} (h : N.Envelope k s)

include h in
theorem pull_cost : (pull C M B).2 ≤
    LogSquaredBudget (testA (degree k) B.fee) (testB (degree k) B.fee) s d := by
  rw [pull]
  cases allowed C M with
  | none => exact Nat.zero_le _
  | some z => exact rate B (degree k) d s (short C h) _ _

end Clamp
end GI.LogSquared.Central
