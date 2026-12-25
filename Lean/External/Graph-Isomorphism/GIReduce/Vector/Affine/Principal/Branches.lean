module

public import GIReduce.Vector.Affine.Principal.Transport

@[expose] public section

/-!
# Restoring the whole group above a letter image

Compute the subgroup index and one representative per right coset
by permutation sifting. Only the projective answers are merged.
A single solvable scalar correction at the end suffices, regardless
of the number of branches.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module Transport GI.Faithful
open GI.Position.Batches Ordinary GI.Position.BudgetTest GI.Primitive

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d}

namespace LetterCover

variable (C : N.LetterCover) (v u : N.V)

def index := N.domain.order N.gens / N.domain.order C.gens

theorem index_eq : C.index = C.H.index := by
  rw [index,N.domain.order_eq,N.domain.order_eq,N.generated,Subgroup.card_top]
  exact (congrArg (· / Nat.card C.H) C.H.index_mul_card.symm).trans
    (Nat.mul_div_cancel _ Nat.card_pos)

def representatives :=
  transversals N.gens C.index N.π N.points N.faithful N.full C.gens

theorem representative_spec :
    C.representatives.length ≤ C.index ∧ Covers C.H C.representatives :=
  transversals_spec N.gens C.index N.π N.points N.faithful N.full C.gens N.generated
    C.index_eq.ge

def branch (r : N.G) :
    Dispatch.Result {g : C.H | g.val*r ∈ N.projectiveSet v u} 0 (cap C.count+1) where
  answer := C.answer v (N.action.act r⁻¹ u)
  correct := by
    rw [C.answer_exact]
    ext g
    change N.action.adjoint.subspaces.act (N.action.annihilator v) g.val =
        N.action.annihilator (N.action.act r⁻¹ u) ↔
      N.action.adjoint.subspaces.act (N.action.annihilator v) (g.val*r) =
        N.action.annihilator u
    rw [← N.action.move_annihilator,N.action.adjoint.subspaces.act_mul,
      N.action.adjoint.subspaces.act_eq_iff _ (N.action.annihilator u),eq_comm]
  work := C.requests v (N.action.act r⁻¹ u) + 1
  bound := by
    have h := (C.image_exact v (N.action.act r⁻¹ u)).2.2
    omega

def merged : Dispatch.Result (N.projectiveSet v u) 0 (C.index * (cap C.count+1)) :=
  let h : TernaryClosed (N.projectiveSet v u) :=
    fun _ _ _ hg hh hk => N.action.adjoint.subspaces.act_ternary hg hh hk
  let t := Dispatch.Result.gather C.H (C.branch v u) _ C.representative_spec.2 h
  (t.relax (Nat.mul_le_mul_right _ C.representative_spec.1)).shorten
    N.π N.points N.faithful N.full

def vector (hs : N.action.Simple) (hv : v ≠ 0) : LinearAnswer N v u :=
  let y := C.merged v u
  let z := N.restoreLine hs hv y.answer y.correct
  ⟨z.answer,z.exact,y.work + z.charge⟩

theorem vector_bound (hs : N.action.Simple) (hv : v ≠ 0) :
    (C.vector v u hs hv).charge ≤ C.H.index * (cap C.count+1) + (N.dimension+1)^30 := by
  have hm := (C.merged v u).bound
  rw [← C.index_eq]
  apply Nat.add_le_add _ (N.restoreLine_le hs hv _ (C.merged v u).correct)
  omega

end LetterCover
end GI.Vector.Affine.Frame
