module

public import GIReduce.Bound.LogSquared.Central.Cells
public import GIReduce.Bound.LogSquared.Central.Price

@[expose] public section

/-!
# One diagonal comparison and a scalar correction

Represent the independent matches first. Pulling back to the original
group imposes the correlation of all rows, including the full kernel.
The scalar correction works on that complete pullback.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Affine.Frame
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}

open GI.FiniteAlgebra.Transport Equiv
variable [DecidableEq P] {s b : ℕ} {main : CFSG}
variable (D : Projective main d k r a b) (C : Compact N r)
    (h : N.Envelope k s) (u : Chief.FromCover N s) (e : Ends main C) (v w : N.V)

theorem rectangular : Rectangle (Tables.entries (grid D C h u e v w).cell) := by
  rw [agreement]
  exact C.val.rectangle v w

def allowed : Option (GeneratorCoset (Perm (Fin C.val.width))) :=
  match he : (grid D C h u e v w).find with
  | none => none
  | some _ => some (((grid D C h u e v w).success he).coset.project C.val.encode)

theorem allowed_exact :
    C.val.action ⁻¹' answers (allowed D C h u e v w) = C.val.projective v w := by
  ext g
  have hr := rectangular D C h u e v w
  rw [Set.mem_preimage,allowed]
  split
  next he =>
    refine iff_of_false id fun hg => ?_
    have ht := (C.val.projective_iff v w g).mpr hg
    rw [← agreement D C h u e v w] at ht
    exact (grid D C h u e v w).failure hr he (C.val.induce g).outer⁻¹ (fun j => ⟨_,ht j⟩)
  next he =>
    let z := (grid D C h u e v w).success he
    change C.val.action g ∈ (z.coset.project C.val.encode).solutions ↔ _
    rw [GeneratorCoset.project_correct,Chain.action,MonoidHom.comp_apply,
      C.val.injective.mem_set_image,z.coset_iff hr,agreement]
    exact C.val.projective_iff v w g

variable (B : Cyclic.Block)

def aligned := N.solve C.val.action (engine B) (allowed D C h u e v w)

theorem aligned_exact : answers (aligned D C h u e v w B).1 = C.val.projective v w :=
  (N.solve_exact C.val.action (engine B) _).trans (allowed_exact D C h u e v w)

def finish (hs : N.action.Simple) : LinearAnswer N v w :=
  let z := aligned D C h u e v w B
  let y := C.val.adjust v w (engine B) hs z.1 (aligned_exact D C h u e v w B)
  ⟨y.answer,y.exact,total D C h u e v w + z.2 + y.charge⟩

end GI.LogSquared.Central
