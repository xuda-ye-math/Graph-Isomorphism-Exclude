module

public import GIReduce.LogSquared.Positions.TreePassiveRoundDetect

@[expose] public section

/-!
# Read each surviving simple group faithfully over an original active field
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup
variable {B I P : Type} [Group B] [Group P] {U : I → Type} [∀ i, Group (U i)]
    (A : Named B I) (σ : B →* P) (label : ∀ i, B →* U i)
    (data : Labels A σ label)

open GI.Abelian.Types GI.FiniteAlgebra Movement
variable {J : Type} {T : J → Type} [∀ j, Group (T j)] [∀ j, Finite (T j)]
    [∀ j, IsSimpleGroup (T j)] [∀ j, Group.IsPerfect (T j)]
    (π : B →* ∀ j, T j) [Group.IsSolvable π.ker] (hp : Surjective π)
    (m : ℕ) [Finite B] (hb : Nat.card B ≤ 2^m) {r : ℕ}
    [∀ i, Finite (A.E i)] (hw : ∀ i, A.width i ≤ r)
    (hs : ∀ j, r^2 < Simple.minIndex (T j))

include data hp hb hw hs in
theorem terminal_representation [Group.IsSolvable σ.range] (j : J) :
    ∃ i, squareAction (T j) (A.E i) r := by
  let F := terminalAxis π m j
  let _ := terminal_perfect π m j hb
  let _ := terminal_solvable π m j
  have ho := terminal_onto π hp m j
  have ha : ∃ i, A.active F i := by
    by_contra! hn
    obtain ⟨x,hx⟩ := exists_ne (1 : T j)
    obtain ⟨y,rfl⟩ := ho x
    have he : y.val = 1 := data.detect _ (perfect_silent σ F y.property)
      (fun i => inactive A σ label data i (hn i) y.property)
    exact hx (by rw [show y = 1 from Subtype.ext he,map_one])
  obtain ⟨i,x,hx,v,hv⟩ := ha
  let _ : Finite (A.V i) := Module.finite_of_finite (A.E i)
  exact ⟨i,detected_action (A.action i) F (terminalRead π m j) ho
    ((A.vector_size i).trans (Nat.pow_le_pow_right (by decide) (hw i))) (hs j) x hx v hv⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

