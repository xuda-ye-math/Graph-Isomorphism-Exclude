module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Grid
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Leaf

@[expose] public section

/-!
# A batch of homogeneous solves followed by one ambient table

The batch bound counts repeated requests. Each successful table
answer is clipped again before leaving the current affine frame.
A failed validation terminates immediately without any more calls.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Terminal.Principal

open GI.Faithful GI.Tables GI.Bound GI.Quartic

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {L : Type} [Group L] {M N : Affine.Frame.{0,0} p P d} {μ : N.G →* L}
    {r : Rates} {wt ct : Monomial}
    (T : TablesAt N μ n r (size.eval (Scales.mk d).P n)
      (wt.eval (workScale d) n) (ct.eval (Scales.mk d).P n))
    (l : Descent.Denominator N μ)
    (i : Subframe N μ M) (hz : M.Bounds n) (C : M.Restriction) (x : M.VectorPair)

def collect (hd : 5 ≤ d) (main : GI.CFSG.Factors) (S : C.child.Chief) :
    Stage d n r (Relative.presentation N) μ (C.GoodGrid x.source x.target)
      (M.dimension^2 * (leafWork wt).eval (workScale d) n)
      (M.dimension^2 * ct.eval (Scales.mk d).P n) := by
  let A := leaf hd main T (child i C) (C.bounds hz) S
  let B := fun y => (A y).body
  refine ⟨(C.batch x.source x.target).substitute B,?_,?_⟩
  · intro f hf
    rw [Query.run_substitute]
    apply C.batch_exact
    intro y hy
    exact (A y).valid f fun z h => hf z (by
      rw [Query.requests_substitute]
      exact List.mem_flatMap.mpr ⟨y,hy,h⟩)
  intro f
  have h := (C.batch_bound x.source x.target (Query.induced B f) hz).substitute
    (fun y _ => (A y).priced f)
  simp only [Query.Limits.thenRun,Nat.zero_add] at h
  exact h

def submit (hs : M.action.Simple) (A : C.Grid) :
    Stage d n r (Relative.presentation N) μ
      (fun z => C.GoodGrid x.source x.target A → x.Good z)
      (wt.eval (workScale d) n) (ct.eval (Scales.mk d).P n) := by
  by_cases ht : test l i C A = true
  · let t := T i hz (grid l i C A ht) (grid_visible l i C A ht) (grid_measure l i C A ht hz)
    refine t.map (fun z => (M.clip z).data) ?_
    intro z hz h
    refine ⟨?_,(M.clip _).short⟩
    rw [Affine.Frame.clip_eq _ (by rw [Nat.card_eq_fintype_card,← sq]; exact hz.2)]
    exact hz.1.trans (grid_exact l i C A ht hs x h)
  exact (Stage.done M.reject.data
    (fun h => False.elim (ht (test_of_good l i C A x h)))).widen (Nat.zero_le _) (Nat.zero_le _)

end GI.Vector.Homogeneous.Terminal.Principal
