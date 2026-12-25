module

public import GIReduce.LogSquared.Positions.TreeAnchors
public import GITheory.Group.Services.Search.Piece

@[expose] public section

/-!
# Computing membership in the corrected kernel from the given label generators
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] {r : ℕ} (h : LinearLayout A w u r p)

open Discrepancy
variable {S : Type} [Group S] (f : S →* HeavyProduct D) (hi : Function.Injective f)

attribute [local instance] productEq
variable [Fintype ι] [DecidableEq S] (s : List S) (hs : listGroup s = ⊤)
    (B : Finset (Heavy A w u))
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (ρ : ProjectiveRight F S V) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F]

def complementList := fullList _ _ (outside_eq D f hi s hs B)

theorem complement_top : listGroup (complementList D f hi s hs B) = ⊤ :=
  fullList_eq _ _ _

theorem complement_length :
    (complementList D f hi s hs B).length ≤ Fintype.card D.lifted.Point ^ 2 := by
  rw [complementList,fullList,liftList_length]
  exact freeze_count D f hi s _

def kernelCheck :=
  Batch.member ρ b _ (complementList D f hi s hs B)
    ((labelDomain D f hi).member (freeze D f hi s B))

theorem kernelCheck_iff (d : S) :
    kernelCheck D f hi s hs B ρ b d ↔ d ∈ correctedKernel D f hi ρ B := by
  apply Batch.member_iff ρ b _ _ (Discrepancy.separate _ _ (Discrepancy.joint B (label_joint D f hi))) _
    (complement_top D f hi s hs B)
  intro g
  rw [Service.Domain.member_iff,inside_eq D f hi s hs B]

end Chart

end Mixed
end GI.LogSquared.Positions
end

