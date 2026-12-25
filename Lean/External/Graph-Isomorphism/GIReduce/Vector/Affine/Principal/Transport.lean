module

public import GIReduce.Vector.Affine.Principal.Letters

@[expose] public section

/-!
# One projective transporter on an alternating-product image

The ordinary P4 invocation uses one source and one target subspace
in the prime-field operator algebra. Its dimension is at most the
square of the input module dimension.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module Transport GI.Faithful
open GI.Position.Batches Ordinary GI.Position.BudgetTest GI.Primitive

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d}

namespace LetterCover

variable (C : N.LetterCover) (v u : N.V)

abbrev scalar (p : ℕ) [Fact p.Prime] := Basis.singleton (Fin 1) (ZMod p)

def imageAnswer :=
  C.input.solve (Mixed.Operations.ofFieldBasis _ (scalar p)) (scalar p)
    N.opBasis (fun _ : Fin 1 => N.annRows v) (fun _ : Fin 1 => N.annRows u)
    (MonoidHom.id _) C.action

def requests :=
  C.input.count (Mixed.Operations.ofFieldBasis _ (scalar p)) (scalar p)
    (C.action.comap (MonoidHom.id _)) N.opBasis (fun _ : Fin 1 => N.annRows v)
    (fun _ : Fin 1 => N.annRows u)

def cap (m : ℕ) :=
  2 ^ ((2*alternatingConstant + 2700)*max 1 m*height (height (max 1 m)))

theorem image_exact :
    (∀ g : C.H, C.project g ∈ answers (C.imageAnswer v u) ↔ g.val ∈ N.projectiveSet v u) ∧
    (∀ z, C.imageAnswer v u = some z → z.generators.length ≤ C.count^2) ∧
    C.requests v u ≤ cap C.count := by
  obtain ⟨he,hl,hc⟩ := C.input.effective_transport (scalar p) N.opBasis
    (fun _ : Fin 1 => N.annRows v) (fun _ : Fin 1 => N.annRows u)
    (MonoidHom.id _) C.action Function.surjective_id
  refine ⟨?_,?_,?_⟩
  · intro g
    rw [imageAnswer,he]
    simp only [Set.mem_ofPred_eq,N.annRows_spec,C.subspace_project,forall_const,projectiveSet]
  · simpa only [imageAnswer,sq,Fintype.card_fin] using hl
  · simpa only [requests,cap,Letters.Input.size,Fintype.card_fin] using hc

def answer := C.lifts.pullAnswer 1 (C.imageAnswer v u)

theorem answer_exact :
    answers (C.answer v u) = C.H.subtype ⁻¹' N.projectiveSet v u := by
  let top := RightSet (listGroup (asMembers C.H C.gens rfl)) (1 : C.H)
  have ht : top = Set.univ := by
    ext g
    rw [show top = _ from rfl,mem_rightSet,asMembers_generated]
    exact iff_of_true (Subgroup.mem_top _) trivial
  have hs : answers (C.imageAnswer v u) ⊆ C.project '' top := by
    rw [ht,Set.image_univ,Set.range_eq_univ.mpr C.onto]
    exact Set.subset_univ _
  have he := C.lifts.pullAnswer_exact 1 (C.imageAnswer v u) hs
  change answers (C.answer v u) = top ∩ C.project ⁻¹' answers (C.imageAnswer v u) at he
  rw [he,ht,Set.univ_inter]
  exact Set.ext ((C.image_exact v u).1)

omit [DecidableEq P] in
theorem ambient_size (N : Frame.{0,0} p P d) : N.opData.dimension ≤ N.dimension ^ 2 := by
  rw [Coordinates.dimension_eq,N.dimension_eq,sq,← Module.finrank_linearMap]
  exact Submodule.finrank_le N.action.operators.toSubmodule

end LetterCover
end GI.Vector.Affine.Frame
