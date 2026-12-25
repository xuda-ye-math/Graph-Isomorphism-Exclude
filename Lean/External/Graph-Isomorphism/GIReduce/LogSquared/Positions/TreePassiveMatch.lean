module

public import GIReduce.LogSquared.Positions.TreePassiveSpans

@[expose] public section

/-!
# Lift span alignments and certify the preliminary representatives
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

variable [Fintype I] [DecidableEq I] (B : Finset I)

variable (h : Labels A ρ.toPerm f)
    {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F]

open GI.LogSquared.Coordinates Discrepancy
variable (u : I → ℕ) (hu : ∀ i, Nat.card (T i) ≤ 2^u i)
variable (x y : V)
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] {e m : ℕ}
    (field : Basis (Fin e) (ZMod p) F) (a : Basis (Fin m) F C)

abbrev space := R.orbitSpan (corrected A ρ.toPerm f h B R) x

include hs hu in
def matchSpans : Stack.Reply
    (Batch.fiber R (space A ρ f B h R x) (space A ρ f B h R y)) :=
  let o := (output A ρ f D s hs B h R b u hu).1
  Batch.merge R _ _ _ _ _ (fun g => (preliminaryUnit A ρ f D s hs B h R b u x y field a g).isSome)
    (Batch.included R _ x) o.generated o.covers (preliminaryUnit_iff A ρ f D s hs B h R b u hu x y field a)
    D

include hs hu in
theorem unit_carries (g : S) (hg : R.aligns (space A ρ f B h R x)
    (space A ρ f B h R y) g) :
    (space A ρ f B h R x).map
      (R.move g ((preliminaryUnit A ρ f D s hs B h R b u x y field a g).getD 1)).toLinearMap =
        space A ρ f B h R y := by
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp
    ((preliminaryUnit_iff A ρ f D s hs B h R b u hu x y field a g).mpr hg)
  rw [hc,Option.getD_some]
  have he := R.correction_some field a b _ _ g (u := c) hc
  rw [(preliminaryRows_spec A ρ f D s hs B h R b u hu x).2.2,
    (preliminaryRows_spec A ρ f D s hs B h R b u hu y).2.2] at he
  exact he

omit [Fact p.Prime] [Algebra (ZMod p) F] in
include hs hu in
theorem match_calls :
    (reps A ρ f D s hs B h R b u).length + 1 ≤ cap B u + 1 :=
  Nat.succ_le_succ (output A ρ f D s hs B h R b u hu).2.1


end Passive

end Mixed
end GI.LogSquared.Positions
end

