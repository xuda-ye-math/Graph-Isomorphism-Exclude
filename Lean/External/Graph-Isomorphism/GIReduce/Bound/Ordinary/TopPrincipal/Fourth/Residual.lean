module

public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Check

@[expose] public section

/-!
# Removing the scalar inside a partial projective coset

The validated generator list preserves the source line. Restrict it to
this line and solve one affine equation. Only containment of all exact
vector solutions in the candidate coset is used for completeness.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.Valid

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}
    {x : N.VectorPair} {b : GeneratorCoset N.G} (h : Valid x b) (hs : N.action.Simple)

include h hs in
theorem on_line (g : N.G) (hg : g ∈ listGroup b.generators) :
    N.action.act g x.source ∈ N.action.line N.opBasis x.source :=
  N.action.ann_le_line N.opBasis hs x.left (stable x b h g hg).ge

def frame : Dispatch.Frame p P where
  G := listGroup b.generators
  V := N.action.line N.opBasis x.source
  π := N.π.comap (listGroup b.generators).subtype
  faithful := fun _ _ e => Subtype.ext (N.faithful e)
  points := N.points
  full := N.full
  gens := asMembers (listGroup b.generators) b.generators rfl
  generated := asMembers_generated _ _ _
  action := N.action.onLine N.opBasis x.source (listGroup b.generators) (h.on_line hs)
  coords := N.lineData x.source
  solvable := N.action.onLine_solvable N.opBasis x.source _ (h.on_line hs)
    (N.endomorphism_field hs (nontrivial_of_ne _ _ x.left))

theorem dimension_le : (h.frame hs).dimension ≤ N.dimension := by
  rw [Dispatch.Frame.dimension_eq,N.dimension_eq]
  exact Submodule.finrank_le (N.action.line N.opBasis x.source)

def initial : (h.frame hs).V :=
  (⟨x.source,N.action.mem_line N.opBasis _⟩ : N.action.line N.opBasis x.source)

def final : (h.frame hs).V :=
  (⟨N.action.act b.rep⁻¹ x.target,N.action.ann_le_line N.opBasis hs x.left
    ((equalRows_iff _ _).mp h.1).ge⟩ : N.action.line N.opBasis x.source)

def equation : Dispatch.Affine (h.frame hs) where
  f g := (h.frame hs).action.act g (h.initial hs) - h.initial hs
  cocycle g k := by
    dsimp only
    rw [(h.frame hs).action.act_mul,map_sub,sub_add_sub_cancel]
  target := h.final hs - h.initial hs

theorem solutions : (h.equation hs).solutions =
    {g : listGroup b.generators | g.val * b.rep ∈ x.solutions} := by
  ext g
  change (h.frame hs).action.act g (h.initial hs) - h.initial hs =
    h.final hs - h.initial hs ↔ _
  rw [sub_left_inj]
  apply Iff.trans Subtype.ext_iff
  change N.action.vectors.act x.source g.val = N.action.vectors.act x.target b.rep⁻¹ ↔
    N.action.vectors.act x.source (g.val * b.rep) = x.target
  rw [N.action.vectors.act_mul,N.action.vectors.act_eq_iff _ x.target,eq_comm]

variable [DecidableEq P]

def run := (h.equation hs).solve (Dispatch.effective p P)

theorem run_le : (h.run hs).work ≤ (N.dimension + 1)^30 :=
  ((h.equation hs).solve_work _).trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right (h.dimension_le hs) 1) 30)

def answer : N.Raw :=
  Dispatch.Result.shift (listGroup b.generators).subtype b.rep (h.run hs).answer

theorem exact_answer (he : x.solutions ⊆ b.solutions) :
    answers (h.answer hs) = x.solutions := by
  erw [answer,Dispatch.Result.shift_exact,(h.run hs).correct,h.solutions hs,
    Dispatch.Result.shifted_hits]
  exact Set.inter_eq_self_of_subset_left he

end GI.Vector.Affine.Frame.Coordinate.Valid
