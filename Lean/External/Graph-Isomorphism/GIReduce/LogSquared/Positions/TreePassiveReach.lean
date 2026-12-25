module

public import GIReduce.LogSquared.Positions.TreePassivePermitted

@[expose] public section

/-!
# Only smaller complementary problems are requested in the recursive branch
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

theorem eligible_requests (g : ∀ j, job j) {a₀ : ℕ} (hM : 0 < M)
    (he : 2*a₀ ≤ M) (ha : ∀ i, u i ≤ a₀) :
    ∀ j ∈ (driver).requests g, eligible j := by
  obtain ⟨ls,cs,rs,hg,_,_,hcs⟩ := trace A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect main pick g
  rw [hg]
  apply issued
  rcases hcs with rfl | ⟨hm,rfl⟩
  · exact fun j hj => False.elim (List.not_mem_nil hj)
  intro j hj
  obtain ⟨hd,hl,_⟩ :=
    common_drop A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect (left (right g)) hM he ha hm j hj
  exact ⟨hd,hl⟩

theorem guarded_node (r : ∀ j : Subtype eligible, job j.val) {a₀ : ℕ} (hM : 0 < M)
    (he : 2*a₀ ≤ M) (ha : ∀ i, u i ≤ a₀) :
    ∃ g : ∀ j, job j, (limited).run r = some ((driver).run g) ∧
      ((limited).requests r).map Subtype.val = (driver).requests g ∧
      (limited).localCost r = (driver).localCost g := by
  let ok := all_jobs A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect
  refine ⟨@padReplies _ _ eligible decOk ok r,@guarded_spec _ _ _ eligible decOk ok r driver ?_⟩
  exact eligible_requests A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect main pick _ hM he ha

end Passive

end Mixed
end GI.LogSquared.Positions
end

