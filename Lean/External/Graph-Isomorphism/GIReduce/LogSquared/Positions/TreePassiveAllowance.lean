module

public import GIReduce.LogSquared.Positions.TreePassiveResult

@[expose] public section

/-!
# The node and all issued child potentials fit in the parent allowance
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

variable [∀ i, Finite (A.E i)] [Finite F] [Module.Finite F V] [Module.Finite F C]
    (main : CFSG)
    [eq : ∀ c : GeneratorCoset S, DecidableEq (Subgroup (listGroup c.generators))]
    (pick : ∀ c : GeneratorCoset S, GI.Supplement.Chooser
      (join (A.onGroup (listGroup c.generators).subtype)
        (ρ.comap (listGroup c.generators).subtype).toPerm.ker t))

open Blocks.Phases
local notation "pre" => commonRun A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect
local notation "post" => following A ρ f D s hs h R b u hu x y field a M t main pick

local notation "smallJob" => branchReply R x y (terminalGroup f)
local notation "bigJob" => Blocks.Phases.Answer (Work.Reply pre) (reply A ρ R x y t)
local notation "job" => Blocks.Phases.Answer smallJob bigJob
local notation "leaf" => terminal f D s hs u hu R a x y field b
local notation "grow" => expanded A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect main pick

open FrameTree FrameTree.Levels
local notation "driver" => compareNode A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect main pick

local notation "eligible" => Permitted (S := S) (K := Task A ρ t)
  (J := Work.Job pre) Sigma.fst (Work.dim pre) (e*n) u M
local notation "decOk" => permittedDec (S := S) (K := Task A ρ t)
  (J := Work.Job pre) Sigma.fst (Work.dim pre) (e*n) u M
local notation "limited" => @guarded _ _ _ eligible decOk driver

variable {a₀ : ℕ} (hM : 0 < M) (he : 2*a₀ ≤ M) (ha : ∀ i, u i ≤ a₀)

include hM he ha in
theorem allowance (g : ∀ j : Subtype eligible, job j.val) (c₀ : ℕ) (c : I → ℕ)
    (hc : ∀ i, 2*w i ≤ c i) {r : ℕ} (hr : ∀ i, A.width i ≤ r)
    (hk : Fintype.card I + 1 ≤ 2^r) :
    ∃ (ls : List S) (cs : List (pre).Job) (rs : List (Task A ρ t)),
      ((limited).requests g).map Subtype.val =
        ls.map Sum.inl ++ cs.map (Sum.inr ∘ Sum.inl) ++ rs.map (Sum.inr ∘ Sum.inr) ∧
      ls.length ≤ 2^M ∧ rs.length ≤ 1 ∧
      mass (e*n) c₀ c Finset.univ +
        (cs.map (fun j => potential (pairBits r t Test.familyCap + 3) ((pre).dim j) c₀
          (rest j.1 c) (rest j.1 u) M)).sum ≤
          potential (pairBits r t Test.familyCap + 3) (e*n) c₀ c u M ∧
      ∀ j ∈ cs, (pre).dim j ≤ e*n ∧ depth (rest j.1 u) Finset.univ M < depth u Finset.univ M ∧
        ∑ i ∈ j.1, u i ≤ M + 4*t*a₀ := by
  obtain ⟨f',_,hq,_⟩ := guarded_node A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect main pick g hM he ha
  obtain ⟨ls,cs,rs,ht',hl,hz,hs,hd⟩ :=
    ledger A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect main pick f' c₀ c hc hr hk hM he ha
  refine ⟨ls,cs,rs,hq.trans ht',hl,hz,?_,?_⟩
  · exact potential_step _ _ _ _ _ _ Sigma.fst (pre).dim cs hs (fun j hj => (hd j hj).2.1)
  · intro j hj
    rw [rest_depth]
    exact hd j hj

end Passive

end Mixed
end GI.LogSquared.Positions
end

