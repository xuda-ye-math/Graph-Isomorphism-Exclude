module

public import GIMachine.First.Affine.Refine.Leaf

@[expose] public section

/-!
# Bounded descent to a single leaf of the refinement

Every nonstationary step strictly reduces the difference of endpoint
ranks. At a chief interval the state is unchanged. The order bound on
the upper endpoint holds throughout both kinds of transition.
-/

noncomputable section

namespace GI.RAM.First.Affine.Refine

open GI.Tables.Fixed

variable {d k : ℕ} {x : ImageTask d k}

structure Span (x : ImageTask d k) where
  bot : Node x
  top : Node x
  lt : bot.group < top.group
  cap : Nat.card top.group ≤ SplitWork.threshold x

namespace Span

variable (D : Splitter d k) (i : ℕ) (S : Span x)

def branch : Verdict S.bot S.top → Span x
  | .chief _ => S
  | .split M lo hi =>
    if i < Nat.card M.group then
      ⟨S.bot, M, lo, (Subgroup.card_le_of_le hi.le).trans S.cap⟩
    else ⟨M, S.top, hi, S.cap⟩

def step : Span x := S.branch i (D.ask x S.bot S.top S.lt).1

def path (n : ℕ) := (step D i)^[n] S

def result := emit S.bot S.top i

theorem at_leaf (n : ℕ) (bound : S.top.rank - S.bot.rank < n) :
    (S.path D i n).result i = leaf (D.refineBelow x S.bot S.top S.lt).1 i := by
  induction n generalizing S with
  | zero => omega
  | succ n ih =>
    obtain ⟨B,U,lt,cap⟩ := S
    dsimp only at bound ⊢
    rw [Splitter.refineBelow]
    cases he : D.ask x B U lt with
    | mk v fee =>
      cases v with
      | chief c =>
        have eq : step D i (mk B U lt cap) = mk B U lt cap := by
          simp only [step, he, branch]
        rw [path, Function.iterate_fixed eq]
        rfl
      | split M lo hi =>
        have := B.rank_mono M lo
        have := M.rank_mono U hi
        rw [path, Function.iterate_succ_apply]
        simp only [step, he, branch, leaf]
        split
        · exact ih ⟨B, M, lo, (Subgroup.card_le_of_le hi.le).trans cap⟩ (by dsimp; omega)
        · exact ih ⟨M, U, hi, cap⟩ (by dsimp; omega)

theorem terminal :
    (S.path D i (x.b*x.b+1)).result i = leaf (D.refineBelow x S.bot S.top S.lt).1 i :=
  S.at_leaf D i _ (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (by
    rw [← pow_two]
    exact S.top.rank_bound)))

end Span
end GI.RAM.First.Affine.Refine
