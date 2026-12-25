module

public import GIReduce.LogSquared.Positions.TreePassiveNode

@[expose] public section

/-!
# Full cyclic answer from scheduled batches and one optional residual comparison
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
variable (x y : V)
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] {e m : ℕ}
    (field : Basis (Fin e) (ZMod p) F) (a : Basis (Fin m) F C)

variable (M t : ℕ) (meet : ∀ q : Coupling.Pair S, q.Reply)
variable [∀ i, Finite (A.E i)] [Finite F] [Module.Finite F V] [Module.Finite F C]
    (main : CFSG) [fv : ∀ i, Fintype (A.V i)] [dv : ∀ i, DecidableEq (A.V i)]
    [fc : ∀ i, Fintype (A.covectors i)] [dc : ∀ i, DecidableEq (A.covectors i)]
    [eq : ∀ c : GeneratorCoset S, DecidableEq (Subgroup (listGroup c.generators))]
    (pick : ∀ c : GeneratorCoset S, GI.Supplement.Chooser
      (join (A.onGroup (listGroup c.generators).subtype)
        (ρ.comap (listGroup c.generators).subtype).toPerm.ker t))

open Blocks.Phases
local notation "frontPlan" => tests A ρ f D s hs h R b u hu x y field a M t meet
local notation "lastPlan" => following A ρ f D s hs h R b u hu x y field a M t main pick

theorem phase_order {U W P Z : Type} {L : U → Type} {N : W → Type}
    (l : Query L P) (r : P → Query N Z) (g : ∀ j, Blocks.Phases.Answer L N j) :
    (both l r).requests g = (l.requests (left g)).map Sum.inl ++
      ((r (l.run (left g))).requests (right g)).map Sum.inr := by
  rw [both,Query.requests_bind,Query.run_substitute,Query.requests_substitute,
    Query.requests_substitute]
  apply congrArg₂ (· ++ ·)
  · change (l.requests (left g)).flatMap _ = _
    generalize l.requests (left g) = l'
    induction l' with
    | nil => rfl
    | cons i l ih => rw [List.flatMap_cons,ih]; rfl
  · let z := r (l.run (left g))
    change (z.requests (right g)).flatMap _ = (z.requests (right g)).map _
    generalize z.requests (right g) = l'
    induction l' with
    | nil => rfl
    | cons i l ih => rw [List.flatMap_cons,ih]; rfl

include hs hu main in
def node := checked R a x y D s hs field b (both frontPlan lastPlan)

include hs hu main in
theorem node_trace (g : ∀ j, Blocks.Phases.Answer
    (fun B => Stack.Reply (testAt A ρ f D s hs h R b u hu x y field a t B)) (reply A ρ R x y t) j) :
    let z := (frontPlan).run (left g)
    let jobs := ((lastPlan) z).requests (right g)
    (node A ρ f D s hs h R b u hu x y field a M t meet main pick).requests g =
      (if zeroTest b x || zeroTest b y then [] else
        (FrameTree.batches u Finset.univ M t).map Sum.inl ++ jobs.map Sum.inr) ∧
      jobs.length = if z.answer.isSome then 1 else 0 := by
  intro z jobs
  refine ⟨?_,?_⟩
  · rw [node,checked_requests]
    split
    · rfl
    exact (phase_order frontPlan lastPlan g).trans
      (congrArg (fun l => l.map Sum.inl ++ jobs.map Sum.inr)
        (tests_trace A ρ f D s hs h R b u hu x y field a M t meet (left g)))
  · exact dispatch_count A ρ f R x y (fun B => corrected A ρ.toPerm f h B R)
      (fun B => sectionAt A ρ f D s hs B h R b u hu x field a)
      (fun B => stepAt A ρ f D s hs B h R b u hu x y field a)
      u M t h (fun B => commutes A ρ.toPerm f h B R) a D main pick z (right g)

end Passive

end Mixed
end GI.LogSquared.Positions
end

