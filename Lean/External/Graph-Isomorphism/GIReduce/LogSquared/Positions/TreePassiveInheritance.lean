module

public import GIReduce.LogSquared.Positions.TreePassiveBatchRange

@[expose] public section

/-!
# Preserve the passive image constraints on each complementary job
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup Batch
variable {S I X Y : Type} [Group S] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {T : I → Type} [∀ i, Group (T i)]
    (A : Named S I) (ρ : RightAction S Y) (f : ∀ i, S →* T i)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

open GI.Service
variable [DecidableEq S] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (D : Service.Domain S X) (s : List S) (hs : listGroup s = ⊤)

variable [Fintype I] [DecidableEq I]

variable (h : Labels A ρ.toPerm f)
    {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F]

open GI.LogSquared.Coordinates Discrepancy
variable (u : I → ℕ) (hu : ∀ i, Nat.card (T i) ≤ 2^u i)
variable (x y : V) (M t : ℕ)
    (ht : Through A f) (w : I → ℕ) (hw : ∀ j, Periods (T j) (2^w j))
variable [fv : ∀ i, Fintype (A.V i)] [dv : ∀ i, DecidableEq (A.V i)]
    [fc : ∀ i, Fintype (A.covectors i)] [dc : ∀ i, DecidableEq (A.covectors i)]

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] {e m : ℕ}
    (field : Basis (Fin e) (ZMod p) F) (a : Basis (Fin m) F C)
open Blocks.Operators
attribute [local instance] Blocks.Operators.tower
  Blocks.Operators.finiteOp Blocks.Operators.spaceFinite
variable [Finite V] [Module (ZMod p) V] [IsScalarTower (ZMod p) F V]

open Coupling
attribute [local instance] indexEq
variable (data : ∀ (B : Finset I) (q : Success R (corrected A ρ.toPerm f h B R) x y)
    (i : Batch.Index A B t Test.familyCap) (g : source A ρ.toPerm f h B R x),
    orderedData A ρ f D s hs B h R b u hu x y t Test.familyCap i ht field a q g)
    (meet : ∀ (B : Finset I) (j : Pair (source A ρ.toPerm f h B R x)), j.Reply)
    (intersect : ∀ j : Pair S, j.Reply)

open FrameTree FrameTree.Levels
local notation "parent" => commonRun A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect

theorem child_range (j : (parent).Job) : (child A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect j).incl.range ≤ (Discrepancy.outside f ρ.toPerm j.1).range :=
  batch_range A ρ f D s hs j.1 h R b u hu x y t Test.familyCap ht w hw field a
    (data j.1) (meet j.1) j.2

theorem passive_range (j : (parent).Job) : (perm (child A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect j).incl).toPerm.range ≤ ρ.toPerm.range := by
  rw [perm,RightAction.toPerm_ofPerm]
  rintro z' ⟨g,hg⟩
  obtain ⟨z,hz⟩ := child_range A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect j
    (show (child A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect j).incl g ∈ _ from ⟨g,rfl⟩)
  exact ⟨z,(congrArg Prod.snd hz).trans hg⟩

theorem passive_small (j : (parent).Job) {a₀ : ℕ} (hp : Small a₀ ρ.toPerm.range) :
    Small a₀ (perm (child A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect j).incl).toPerm.range := by
  have hle := passive_range A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect j
  let E := Subgroup.subgroupOfEquivOfLe hle
  exact hp.section_of ⟨_,E.toMonoidHom,E.surjective⟩

theorem passive_solvable (j : (parent).Job) [Group.IsSolvable ρ.toPerm.range] :
    Group.IsSolvable (perm (child A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect j).incl).toPerm.range :=
  Group.isSolvable_of_isSolvable_injective
    (Subgroup.inclusion_injective (passive_range A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect j))

end Passive

end Mixed
end GI.LogSquared.Positions
end

