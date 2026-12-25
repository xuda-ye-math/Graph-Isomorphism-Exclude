module

public import GIReduce.LogSquared.Positions.TreePassiveLeaf

@[expose] public section

/-!
# A bounded leaf dialogue with faithful passive generators and a corrected answer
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

open GI.LogSquared.Coordinates
variable [Fintype I] (h : Labels A ρ.toPerm f)
    (u : I → ℕ) (hu : ∀ i, Nat.card (T i) ≤ 2^u i)

variable {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {m : ℕ} (a : Basis (Fin m) F C) (x y : V)
    {p e n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [DecidableEq F]
    (field : Basis (Fin e) (ZMod p) F) (b : Basis (Fin n) F V)

def leafList := fullList _ _ (leaf_output f D s hs u hu).1.generated

omit [Fact p.Prime] in
theorem leafList_spec :
    listGroup (leafList f D s hs u hu) = ⊤ ∧
    (leafList f D s hs u hu).length ≤ Fintype.card X ^ 2 := by
  refine ⟨fullList_eq _ _ _,?_⟩
  rw [leafList,fullList,liftList_length]
  exact (leaf_output f D s hs u hu).2.2

def terminal : Query (branchReply R x y (terminalGroup f)) (Corrected R x y) :=
  checked R a x y D s hs field b
    (sweep R a x y _ (leafTails f s u) (leaf_output f D s hs u hu).1.covers D)

theorem terminal_trace (g : ∀ j, branchReply R x y (terminalGroup f) j) :
    (terminal f D s hs u hu R a x y field b).requests g =
      if zeroTest b x || zeroTest b y then [] else leafTails f s u := by
  rw [terminal,checked_requests,sweep_trace]

theorem terminal_count {M : ℕ} (hm : ∑ i, u i ≤ M)
    (g : ∀ j, branchReply R x y (terminalGroup f) j) :
    ((terminal f D s hs u hu R a x y field b).requests g).length ≤ 2^M := by
  rw [terminal_trace]
  split
  · exact Nat.zero_le _
  exact (leaf_output f D s hs u hu).2.1.trans (Nat.pow_le_pow_right (by decide) hm)

end Passive

end Mixed
end GI.LogSquared.Positions
end

