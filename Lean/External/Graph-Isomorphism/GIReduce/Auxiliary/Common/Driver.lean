module

public import GIReduce.Auxiliary.Common.Quotient

@[expose] public section

/-!
# The whole chain of common-algebra restarts

The continuation is called on balanced records only. It can finish
with any certified return type, give one proper projection, reject,
or supply a balanced record on a strictly smaller algebra. A proper
projection ends the chain and is never answered inside this loop.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)
variable {H : Type*} [Group H] (B : Side F H V)

variable {R A B} {n t : ℕ} (f : R.Endpoint A n t) (g : R.flip.Endpoint B n t)
    (T : Set (G × H))

variable [Finite M]
namespace Record

variable {f g T} {C : Subalgebra F M} (z : Record f g T C)

variable (f g T) (Z : Type*)

abbrev Visit := ∀ r : Ready f g T, Z ⊕ Restart f g T r.1

inductive Exit
  | done (value : Z)
  | empty (proof : T = ∅)
  | proper (bad : Failure A B R.x T n)

structure Trace (k : ℕ) where
  output : Exit (A := A) (B := B) (R := R) (n := n) T Z
  visits : ℕ
  bound : visits ≤ k+1

variable {f g T Z} (visit : Visit f g T Z) [Module.Finite F M]

def walk (k : ℕ) (r : Ready f g T) (hk : finrank F r.1 ≤ k) :
    Trace (A := A) (B := B) (R := R) (n := n) T Z k :=
  match visit r with
  | .inl a => ⟨.done a,1,Nat.le_add_left _ _⟩
  | .inr (.empty e) => ⟨.empty e,1,Nat.le_add_left _ _⟩
  | .inr (.proper e) => ⟨.proper e,1,Nat.le_add_left _ _⟩
  | .inr (.smaller v h) =>
    match k with
    | 0 => False.elim (Nat.not_lt_zero _ ((dim_drop h).trans_le hk))
    | k+1 =>
      let next := walk k v (Nat.le_of_succ_le_succ ((dim_drop h).trans_le hk))
      ⟨next.output,next.visits+1,Nat.succ_le_succ next.bound⟩

def drive (r : Ready f g T) :=
  walk visit t r (by
    have h : finrank F r.1 ≤ finrank F M := Submodule.finrank_le r.1.toSubmodule
    rwa [finrank_eq_card_basis f.common,Fintype.card_fin] at h)

theorem visits (r : Ready f g T) : (drive visit r).visits ≤ t+1 :=
  (drive visit r).bound

end Record

end Regular

end GI.Auxiliary.Common
