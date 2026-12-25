module

public import GIReduce.Auxiliary.Common.Step

@[expose] public section

/-!
# Restore both spans in at most the dimension of the initial history

The stopping index only uses a basis length. The returned record
contains both explicit lift lists and a proof that all original
labels are retained exactly. An early exit supplies one proper
projected problem.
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

abbrev Ready (f : R.Endpoint A n t) (g : R.flip.Endpoint B n t) (T : Set (G × H)) :=
  Σ C : Subalgebra F M, {_v : Record f g T C // Balanced f.support g.support C}

structure Result (f : R.Endpoint A n t) (g : R.flip.Endpoint B n t) (T : Set (G × H)) (C : Subalgebra F M) (limit : ℕ) where
  answer : Failure A B R.x T n ⊕ {z : Ready f g T // z.1 ≤ C}
  count : ℕ
  bound : count ≤ limit

variable [DecidableEq F] [Finite (RowEnd F V)]
variable {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)

def run {C : Subalgebra F M} (r : Record f g T C) (k : ℕ)
    (hs : Balanced f.support g.support ((meetSpans f.support g.support)^[k] C)) :
    Result f g T C k :=
  match k with
  | 0 => ⟨.inr ⟨⟨C,r,hs⟩,le_rfl⟩,0,le_rfl⟩
  | k+1 =>
    match r.step d with
    | .inl bad => ⟨.inl bad,1,Nat.succ_le_succ (Nat.zero_le _)⟩
    | .inr w =>
      let h := run w k (by rw [Function.iterate_succ_apply] at hs; exact hs)
      ⟨h.answer.map id (fun v => ⟨v.val,v.property.trans (meet_le _ _ _)⟩),
        h.count+1,Nat.succ_le_succ h.bound⟩

omit [DecidableEq F] [Finite (RowEnd F V)] in
theorem stable : Balanced f.support g.support ((meetSpans f.support g.support)^[t] C) := by
  let := Module.Finite.of_basis f.common
  simpa only [finrank_eq_card_basis f.common,Fintype.card_fin] using cap f.support g.support C

def solve := z.run d t (stable (f := f) (g := g) (C := C))

theorem steps : (z.solve d).count ≤ t := (z.solve d).bound

end Record

end Regular

end GI.Auxiliary.Common
