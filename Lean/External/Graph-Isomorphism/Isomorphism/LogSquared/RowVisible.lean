module

public import GIReduce.LogSquared.Coordinates.NativeKernel
public import GIReduce.LogSquared.Coordinates.Input
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Basic

@[expose] public section

/-!
# Visibility of the numbered table

The silent subgroup fixes the labels and stabilizes each nonempty
cell on the left. The second statement uses the original source
vector, so no assertion about faithfulness of the fourth power is needed.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Vector.Affine
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.LogSquared.Models

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d}
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace MatchTable

variable {F : Type} [Field F] [Algebra N.powerBase.K F]
    (A : GI.Vector.Coordinates.Family (N.actionOver F)) (x : N.VectorPair)
    {b : ℕ} (L : Local A b)
    {H : Type} [Group H] (μ : N.G →* H) (hl : μ.ker ≤ N.action.left.ker)
    (hk : ∀ g ∈ N.action.left.ker, ∀ a, A.labels.act a g = a)

include hl hk in
theorem visible : Visible μ (input A x L) := by
  have fixed (g : N.G) (hg : g ∈ μ.ker) (i : Fin (Fintype.card A.I)) :
      A.numbered.labels.act i g = i :=
    A.numbering.injective ((A.relabel_eq A.numbering i g).trans (hk g (hl hg) _))
  constructor
  · intro g hg
    exact Equiv.Perm.ext (fixed _ (μ.ker.inv_mem hg))
  · intro (i : Fin (Fintype.card A.I)) (j : Fin (Fintype.card A.I)) z hz
    change matrix A x L i j = some z at hz
    have he := congrFun (congrFun (matrix_exact A x L) i) j
    change (GeneratorCoset.interpret (matrix A x L i j)).solutions = table A x i j at he
    rw [hz] at he
    change RightSet (listGroup z.generators) z.rep = table A x i j at he
    have hit := mem_rightSet_self (listGroup z.generators) z.rep
    rw [he] at hit
    intro g hg
    rw [← mul_mem_rightSet g z.rep,he]
    refine ⟨?_,?_⟩
    · rw [A.numbered.labels.act_mul,fixed g hg i]
      exact hit.1
    · rw [LinearRight.act_mul,N.actionOver_power,(N.action.left_eq_one g).mp (hl hg)]
      exact hit.2

end MatchTable

namespace Native
variable [Nontrivial N.V] (C : N.Chief) (c : CoverFacts) (main : GI.CFSG)
    (x : N.VectorPair) {b : ℕ} (L : MatchTable.Local (joined C c main) b)

theorem table_visible :
    Visible N.action.left.rangeRestrict (MatchTable.input (joined C c main) x L) :=
  MatchTable.visible _ x L _ (by rw [MonoidHom.ker_rangeRestrict])
    (fun _ hg => invisible C c main hg)

end Native
end GI.LogSquared.Coordinates
end
