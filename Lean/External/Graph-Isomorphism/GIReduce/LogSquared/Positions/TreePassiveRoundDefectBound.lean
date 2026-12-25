module

public import GIReduce.LogSquared.Positions.TreePassiveRoundDescend

@[expose] public section

/-!
# The joint defect of all sufficiently large axes is a normal primary subgroup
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

omit [Finite B] [∀ j, Finite (T j)] [∀ j, IsSimpleGroup (T j)]
    [∀ j, Group.IsPerfect (T j)] [Group.IsSolvable π.ker] in
theorem terminal_kernel (j : J) :
    (terminalRead π m j).ker = π.ker.subgroupOf (terminalAxis π m j) := by
  classical
  ext x
  change terminalRead π m j x = 1 ↔ π x.val = 1
  constructor
  · intro he
    rw [terminal_single,he,Pi.mulSingle_one]
  exact fun h => congrFun h j

omit [Finite B] [∀ j, Finite (T j)] [∀ j, IsSimpleGroup (T j)]
    [∀ j, Group.IsPerfect (T j)] in
theorem terminal_solvable (j : J) : Group.IsSolvable (terminalRead π m j).ker := by
  rw [terminal_kernel]
  exact Group.isSolvable_of_isSolvable_injective
    (f := (terminalAxis π m j).subtype.subgroupComap π.ker)
    (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : π.ker => z.val) h)))

include hp hb hw hs in
theorem terminal_central (j : J) : centralOnSteps A (terminalAxis π m j) π.ker := by
  intro i L W step x hx y
  let _ : Finite (A.V i) := Module.finite_of_finite (A.E i)
  let _ := terminal_perfect π m j hb
  let _ := terminal_solvable π m j
  let _ : Finite (Space L W) := Finite.of_surjective _ (L.submoduleOf W).mkQ_surjective
  have hn : Nat.card (Space L W) ≤ 2^r :=
    (Nat.card_le_card_of_surjective _ (L.submoduleOf W).mkQ_surjective).trans
      ((Nat.card_le_card_of_injective _ W.subtype_injective).trans
        ((A.vector_size i).trans (Nat.pow_le_pow_right (by decide) (hw i))))
  exact irreducible_center (terminalRead π m j) (terminal_onto π hp m j) _
    (simple_step (A.action i) _ step) hn (hs j) x (by rw [terminal_kernel]; exact hx) y

include data hp hb hw hs in
theorem large_primary {p : ℕ} [Fact p.Prime] [Fintype I]
    [∀ i, CharP (A.E i) p] [Group.IsSolvable σ.range] :
    IsPGroup p (jointDefect π m) :=
  residual_primary A σ label data π m hb (terminal_central A π hp m hb hw hs)

end Passive

end Mixed
end GI.LogSquared.Positions
end

