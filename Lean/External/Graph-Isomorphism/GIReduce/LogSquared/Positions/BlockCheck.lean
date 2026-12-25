module

public import GIReduce.LogSquared.Positions.BlockFetch

@[expose] public section

/-!
# No recursive call for incompatible shapes or simultaneous zero ranks
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy FrameTree.Levels
variable {F H I : Type} [Field F] [Group H] (D : Centers F H I)
    [DecidableEq I] [∀ i j, DecidableEq (Iso D i j)] (s : List H)
variable (P : Shape I)
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable (l : List I) {L X : Type} [Group L] (π : L →* H)
    (ρ : RightAction L X) (x y : I → X)

variable (M : Table I H L) (hs : ∀ g, g ∈ s) (hl : ∀ i, i ∈ l)
    (hm : Exact D s P l π ρ x y M)

structure Parameters : Prop where
  necessary : ∀ i g, ρ.act (x i) g = y (D.W.act i (π g)) →
    P.compatible i (D.W.act i (π g))
  empty : ∀ i g, P.compatible i (D.W.act i (π g)) → P.left i = 0 →
    ρ.act (x i) g = y (D.W.act i (π g))

def test (u : H) (i : I) : List (Option (GeneratorCoset L)) :=
  let j := D.W.act i u
  if P.run i j then [(fetch D M i j u).bind Prod.snd]
  else if decide (P.copies i = P.copies j ∧ P.width i = P.width j ∧ P.degree i = P.degree j ∧
    P.left i = P.right j) then [] else [none]

variable (hp : Parameters D P π ρ x y)

include hs hl hm hp in
theorem test_iff (g : L) (i : I) :
    (∀ z ∈ test D P M (π g) i, g ∈ answers z) ↔ ρ.act (x i) g = y (D.W.act i (π g)) := by
  let j := D.W.act i (π g)
  unfold test
  dsimp only
  by_cases hr : P.run i j
  · obtain ⟨z,hz⟩ := fetch_some D s P l π ρ x y M hs hl hm i j (π g) rfl hr
    have he := (fetch_spec D s P l π ρ x y M hm i j (π g) hz).1
    rw [ite_eq_left hr,hz,Option.bind_some]
    simp only [List.mem_singleton,forall_eq,he,arrowSet,Set.mem_ofPred_eq,true_and]
    rfl
  · rw [ite_eq_right hr]
    split
    · rename_i he
      have hc := of_decide_eq_true he
      exact iff_of_true (by simp) (hp.empty i g hc (((skip_iff P i j).mp
        (Bool.eq_false_iff.mpr hr)).resolve_left (not_not.mpr hc)))
    · rename_i he
      apply iff_of_false
      · exact fun h => h none List.mem_cons_self
      · exact fun h => he (decide_eq_true (hp.necessary i g h))

end Blocks

end Mixed
end GI.LogSquared.Positions
end

