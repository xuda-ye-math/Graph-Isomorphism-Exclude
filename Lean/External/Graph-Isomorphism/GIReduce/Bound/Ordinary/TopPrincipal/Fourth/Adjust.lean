module

public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Residual

@[expose] public section

/-!
# Exact bounded replies after the scalar test

Clip an arbitrary table answer before validation. On a successful
test the lifted affine answer is compressed on the original faithful
domain. This also bounds every output on invalid traces.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d}

def compress (N : Frame.{0,0} p P d) (a : N.Raw) : N.Clipped where
  data := a.map fun b => ⟨N.domain.reduce b.generators,b.rep⟩
  short b he := by
    obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp he
    rw [Nat.card_eq_fintype_card,← sq]
    exact N.domain.reduce_bound _

theorem compress_exact (a : N.Raw) : answers (compress N a).data = answers a := by
  cases a with
  | none => rfl
  | some b =>
    change RightSet (listGroup (N.domain.reduce b.generators)) b.rep = _
    rw [N.domain.reduce_eq]
    rfl

variable (hs : N.action.Simple) (x : N.VectorPair)

def adjust : N.Raw → N.Clipped
  | none => N.reject
  | some b => if h : Valid x b then compress N (h.answer hs) else N.reject

theorem adjust_good (a : N.Raw) (hl : x.solutions ⊆ answers a)
    (hu : answers a ⊆ N.projectiveSet x.source x.target) :
    x.Good (adjust hs x a).data := by
  refine ⟨?_,(adjust hs x a).short⟩
  cases a with
  | none => exact Set.Subset.antisymm (Set.empty_subset _) hl
  | some b =>
    have h := valid_of_subset x b hu
    rw [adjust,dite_eq_left h,compress_exact,h.exact_answer hs hl]

def finish (a : N.Raw) : N.Raw := (adjust hs x (N.clip a).data).data

theorem finish_good (a : N.Raw) (hl : x.solutions ⊆ answers a)
    (hu : answers a ⊆ N.projectiveSet x.source x.target)
    (ht : ∀ z, a = some z → z.generators.length ≤ Fintype.card P ^ 2) :
    x.Good (finish hs x a) := by
  rw [finish,clip_eq a (by rw [Nat.card_eq_fintype_card,← sq]; exact ht)]
  exact adjust_good hs x a hl hu

end GI.Vector.Affine.Frame.Coordinate
