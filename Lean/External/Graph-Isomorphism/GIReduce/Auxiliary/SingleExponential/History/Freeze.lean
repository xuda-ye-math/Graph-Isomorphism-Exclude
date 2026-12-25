module

public import GIReduce.Auxiliary.Common.Restore

@[expose] public section

/-!
# Fixed length replay of common span restoration

Freeze the current record on a failure. The flag tells the final
reader to repeat the failed test on that record. A successful run
returns the record after exactly the requested number of steps.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.History

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular

variable {F V M G H : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Ring M] [Algebra F M] [Group G] [Group H] [Finite M]
    {R : Regular F V M} {A : Side F G V} {B : Side F H V}
    {n t : ℕ} (f : R.Endpoint A n t) (g : R.flip.Endpoint B n t) (T : Set (G × H))

abbrev Current := Σ C, Record f g T C
abbrev State := Bool × Current f g T
abbrev Answer := Failure A B R.x T n ⊕ Current f g T

variable {f g T} {C : Subalgebra F M}

def dropBound (z : {r : Record.Ready f g T // r.1 ≤ C}) : Current f g T :=
  ⟨z.val.1,z.val.2.val⟩

variable [Finite (RowEnd F V)] [DecidableEq F]
    {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)

def attempt (x : Current f g T) : Answer f g T :=
  (x.2.step d).map id (fun z => ⟨_,z⟩)

def advance (s : State f g T) : State f g T :=
  if s.1 then s else
    match attempt d s.2 with
    | .inl _ => (true,s.2)
    | .inr z => (false,z)

def result (s : State f g T) : Answer f g T :=
  if s.1 then attempt d s.2 else .inr s.2

theorem frozen (x : Current f g T) (j : ℕ) :
    (advance d)^[j] (true,x) = (true,x) :=
  Function.iterate_fixed (f := advance d) (x := (true,x)) rfl j

variable (z : Record f g T C)

theorem run (j : ℕ)
    (hs : Balanced f.support g.support ((meetSpans f.support g.support)^[j] C)) :
    result d ((advance d)^[j] (false,⟨C,z⟩)) = (z.run d j hs).answer.map id dropBound := by
  induction j generalizing C with
  | zero => rfl
  | succ j ih =>
    have he := hs
    rw [Function.iterate_succ_apply] at he
    rw [Function.iterate_succ_apply,Record.run]
    cases h : z.step d with
    | inl bad =>
      have hf : advance d (false,⟨C,z⟩) = (true,⟨C,z⟩) := by
        simp only [advance,Bool.false_eq_true,ite_false,attempt,h]
        rfl
      rw [hf,frozen]
      simp only [result,ite_true,attempt,h]
      rfl
    | inr w =>
      have hf : advance d (false,⟨C,z⟩) = (false,⟨_,w⟩) := by
        simp only [advance,Bool.false_eq_true,ite_false,attempt,h]
        rfl
      rw [hf,ih w he]
      dsimp only
      cases (w.run d j he).answer <;> rfl

theorem solve :
    result d ((advance d)^[t] (false,⟨C,z⟩)) = (z.solve d).answer.map id dropBound :=
  run d z _ _

end GI.Auxiliary.SingleExponential.History
