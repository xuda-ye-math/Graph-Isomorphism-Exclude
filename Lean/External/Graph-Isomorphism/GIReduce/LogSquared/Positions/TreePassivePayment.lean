module

public import GIReduce.LogSquared.Positions.TreePassiveWeight

@[expose] public section

/-!
# Bound the real request list of a nonterminal node before the residual call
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

theorem common_charge (g : ∀ j, (parent).Reply j) [∀ i, Finite (A.E i)] (c₀ : ℕ) (c : I → ℕ) (hc : ∀ i, 2*w i ≤ c i)
    {r : ℕ} (hr : ∀ i, A.width i ≤ r) (hk : Fintype.card I + 1 ≤ 2^r) :
    (((parent).plan.requests g).map (childCost Sigma.fst (parent).dim c₀ c)).sum ≤
      2^(pairBits r t Test.familyCap + 3) * mass (e*n) c₀ c Finset.univ := by
  obtain ⟨l,hl,he,hq⟩ := common_routed A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect g
  have hn := hl.length_le.trans (pair_count u A.catalogue _ _ _ _ hr hk)
  rw [List.length_map] at hn
  rw [← he]
  refine (pay_list Sigma.fst (parent).dim (e*n) c₀ c w hc l hq).trans ?_
  rw [pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hn (by decide))

theorem common_drop (g : ∀ j, (parent).Reply j) {a₀ : ℕ} (hM : 0 < M) (he : 2*a₀ ≤ M) (hc : ∀ i, u i ≤ a₀)
    (ha : M < ∑ i, u i) (j : (parent).Job) (hj : j ∈ (parent).plan.requests g) :
    (parent).dim j ≤ e*n ∧ depth u (Finset.univ \ j.1) M < depth u Finset.univ M ∧
      ∑ i ∈ j.1, u i ≤ M + 4*t*a₀ := by
  obtain ⟨l,hl,eq,hq⟩ := common_routed A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect g
  rw [← eq] at hj
  obtain ⟨q,h₁,h₂⟩ := List.mem_flatMap.mp hj
  have ht := hl.subset (List.mem_map_of_mem (f := Prod.fst) h₁)
  obtain ⟨hb,hd,hc'⟩ := FrameTree.bounds u Finset.univ M t he (fun i _ => hc i) ha
    ((pairs_iff _ _ _ _ _ _ _ _ _).mp ht).1
  obtain ⟨hm,heq⟩ := (hq q h₁).2 j h₂
  rw [heq]
  exact ⟨hm,FrameTree.drop u _ M hM hb hd,hc'⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

