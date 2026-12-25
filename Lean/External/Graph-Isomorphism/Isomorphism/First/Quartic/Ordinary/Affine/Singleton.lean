module

public import Isomorphism.First.Quartic.First.Linear.Engine.Basic
public import GIMachine.First.Quartic.Projection.Inflation.Linear.Sites
public import GIReduce.Bound.Ordinary.Linear.Return

@[expose] public section

/-!
# The comparison on one position

The single position is the entire mask. The listed interpreter therefore
uses one compact input and one shortened reply. The extra shortening in
the paired comparison fixes that reply, including its generator order.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Engine.Affine

open GI.RAM.QuarticProjection GI.Position GI.Position.Equalizer GI.Faithful.Layer
open GI.RAM.QuarticProjection.Inflation.Linear (valid invoke invoke_eq Realizes)

variable (M : Listed.Model)

theorem shorten_twice (z : Option M.Pair) : M.shorten (M.shorten z) = M.shorten z := by
  cases z with
  | none => rfl
  | some p =>
    simp only [Listed.Model.shorten, BudgetTest.shorten, Option.map_some,
      Inflation.Linear.compress_twice]

variable {G H : Type} [Group G] [Group H] {rate n : ℕ}
    {w : M.S →* Wreath G (Fin M.q)} {f : G →* H} [Finite M.S]
    (i : Fin M.q) (one : (Finset.univ : M.SetOfSlots) = {i})
    (a : M.Pair) (ha : a.solutions ⊆ matched w f)

include one ha in
theorem ready_leaf : valid M w f i (M.compact a) := by
  refine ⟨⟨(compact_exact _ (member_spec M.R) a).le.trans ha,?_⟩,
    compact_short _ (member_spec M.R) a⟩
  rw [← one]
  exact root_ready _ _

theorem fixed_one (D : Service.Domain (M.S × M.S) (GI.Faithful.Layer.Pair n))
    (leaf : AtOne w f rate) (hw : Equalizer.positions w = Equalizer.positions M.w) :
    let e := ready_leaf M i one a ha
    (fixedRun D leaf a ha).data.answer =
      M.shorten (leaf i (M.compact a) e.1 e.2).data.answer := by
  have hc : (Finset.univ : M.SetOfSlots).card = M.q := by simp
  have hq : 0 < M.q := Nat.zero_lt_of_lt i.isLt
  have h := Inflation.Linear.run M leaf hw D.member D.member_iff hq a ha
  let e := ready_leaf M i one a ha
  have hs : Realizes M (invoke M leaf) (valid M w f) {i} a
      (M.shorten (invoke M leaf i (M.compact a))) := Inflation.Linear.singleton e
  rw [← one] at hs
  have he := (hs M.q hc.le).1
  dsimp only
  rw [fixedRun, h.2.2, Listed.Model.custom, he, invoke_eq M leaf _ _ e, shorten_twice]

end GI.Quartic.Large.Linear.Engine.Affine
