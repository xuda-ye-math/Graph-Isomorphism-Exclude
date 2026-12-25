module

public import GIReduce.LogSquared.Positions.BlockCombine

@[expose] public section

/-!
# Combining the quotient scan into one complete short coset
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

open Coupling
variable (hp : Parameters D P π ρ x y) (ks : List L) (τ : H → L)
    (hk : listGroup ks = π.ker) (hτ : Function.RightInverse τ π)
    (f : ∀ q : Pair L, q.Reply)

def successList := s.filterMap (fun u => (branch D P l M ks τ u).run f)

include hs hl hm hp hk hτ in
theorem success_exact :
    (⋃ z ∈ successList D s P l M ks τ f, z.solutions) = hits D π ρ x y := by
  ext g
  rw [Set.mem_iUnion₂]
  have he := branch_iff D s P l π ρ x y M hs hl hm hp ks τ hk hτ f
  constructor
  · rintro ⟨z,hz,hg⟩
    obtain ⟨u,_,hu⟩ := List.mem_filterMap.mp hz
    exact ((he u g).mp (by rw [hu]; exact hg)).2
  · intro hg
    have ha := (he (π g) g).mpr ⟨rfl,hg⟩
    cases h : (branch D P l M ks τ (π g)).run f with
    | none => rw [h] at ha; exact False.elim ha
    | some z =>
      rw [h] at ha
      exact ⟨z,List.mem_filterMap.mpr ⟨_,hs (π g),h⟩,ha⟩

variable {Y : Type} [Fintype Y] [DecidableEq Y] [DecidableEq L] (U : GI.Service.Domain L Y)

include hs hl hm hp hk hτ in
def merge : Stack.Reply (hits D π ρ x y) := by
  let _ := Finite.of_injective _ U.faithful
  let Z := successList D s P l M ks τ f
  have he := success_exact D s P l π ρ x y M hs hl hm hp ks τ hk hτ f
  have hc : TernaryClosed (⋃ z ∈ Z, z.solutions) := he.symm ▸ hits_closed D π ρ x y
  exact ⟨BudgetTest.shorten U.member (GeneratorCoset.mergeSuccesses Z),
    (BudgetTest.shorten_exact _ U.member_iff _).trans
      ((GeneratorCoset.mergeSuccesses_correct Z hc).trans he),
    BudgetTest.shorten_limit _ U.member_iff _⟩

end Blocks

end Mixed
end GI.LogSquared.Positions
end

