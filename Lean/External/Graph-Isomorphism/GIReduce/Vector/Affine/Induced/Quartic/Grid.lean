module

public import GIReduce.Vector.Affine.Principal.Quartic.Images
public import GIReduce.Vector.Affine.Induced.Finish

@[expose] public section

/-!
# The induced projective grid for an ordered image solver

The cells may use different representatives and generator orders
from the original mixed solver. Their solution sets agree at every
entry. All subsequent calls consume the actual ordered output.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Images

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Faithful

variable (A : Images) {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : Frame.{0,0,0} p P d} (C : M.Chain a R) (v w : M.V)

def localAnswer (i j : C.last.Row) :=
  A.merged C.packed.packet.cover (C.last.row v i) (C.last.row w j)

def cell (i j : C.last.Row) :=
  (A.localAnswer C v w i j).map (GeneratorCoset.project C.packed.map)

abbrev grid : Tables.Grid C.Local := ⟨C.last.reps.length,A.cell C v w⟩

theorem entries (i j : C.last.Row) :
    Tables.entries (A.grid C v w).cell i j = Tables.entries (C.grid v w).cell i j := by
  rw [C.grid_exact]
  have he : answers (A.localAnswer C v w i j) =
      C.last.child.projectiveSet (C.last.row v i) (C.last.row w j) := A.exact _ _ _
  rw [← he]
  change answers ((A.localAnswer C v w i j).map (GeneratorCoset.project C.packed.map)) = _
  cases A.localAnswer C v w i j with
  | none => exact (Set.image_empty _).symm
  | some b => exact GeneratorCoset.project_correct _ _

theorem rectangle : Rectangle (Tables.entries (A.grid C v w).cell) := by
  intro i j k l g h t hg hh ht
  rw [A.entries] at hg hh ht ⊢
  exact C.rectangle v w hg hh ht

theorem projective (g : M.G) :
    (∀ j, (C.induce g).base j ∈ Tables.entries (A.grid C v w).cell j
      ((C.induce g).outer⁻¹ j)) ↔ g ∈ C.projective v w := by
  simp only [A.entries]
  exact C.projective_iff v w g

def allowed : Option (GeneratorCoset (Perm C.width)) :=
  match h : (A.grid C v w).find with
  | none => none
  | some _ => some (((A.grid C v w).success h).coset.project C.encode)

theorem allowed_exact : C.action ⁻¹' answers (A.allowed C v w) = C.projective v w := by
  ext g
  rw [Set.mem_preimage,allowed]
  split
  next h =>
    refine iff_of_false id fun hg => ?_
    have he := (A.projective C v w g).mpr hg
    exact (A.grid C v w).failure (A.rectangle C v w) h (C.induce g).outer⁻¹ (fun j => ⟨_,he j⟩)
  next h =>
    let z := (A.grid C v w).success h
    change C.action g ∈ (z.coset.project C.encode).solutions ↔ _
    rw [GeneratorCoset.project_correct,Chain.action,MonoidHom.comp_apply,C.injective.mem_set_image]
    exact (z.coset_iff (A.rectangle C v w) _).trans (A.projective C v w g)

def transport (E : Short.Engine) := M.solve C.action E (A.allowed C v w)

theorem transport_exact (E : Short.Engine) :
    answers (A.transport C v w E).1 = C.projective v w :=
  (M.solve_exact C.action E _).trans (A.allowed_exact C v w)

end GI.Vector.Affine.Frame.Images
