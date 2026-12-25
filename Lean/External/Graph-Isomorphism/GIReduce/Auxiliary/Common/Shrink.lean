module

public import GIReduce.Auxiliary.Common.Window

@[expose] public section

/-!
# An executable common-algebra descent

For a necessary transport constraint on two explicitly generated
subspaces, return an exact rejection, one proper projected task, or
a new full record on a strictly smaller common subalgebra.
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

inductive Descent (f : R.Endpoint A n t) (g : R.flip.Endpoint B n t) (T : Set (G × H))
    (C : Subalgebra F M)
  | empty (proof : T = ∅)
  | proper (bad : Failure A B R.x T n)
  | smaller (D : Subalgebra F M) (lt : D < C) (data : Record f g T D)

variable [Finite (RowEnd F V)] [DecidableEq F]
variable {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)

def shrink (ls ns : List M) (hf : R.Forces A B C z.target (rowSpan F ls) (rowSpan F ns))
    (h : ¬ C ≤ preserving M (rowSpan F ls)) : Descent f g T C := by
  match he : Window.choose f.common z.rows ls ns d with
  | none =>
    apply Descent.empty
    refine z.exact.trans (Forces.reject hf ?_)
    intro hp
    have hh := (Window.choose_iff f.common z.rows ls ns d).mpr hp
    simp [he] at hh
  | some a =>
    let D := Window.stabilizer C (rowSpan F ls)
    let b := Window.embed a
    let m := Window.subalgebra f.common z.rows ls
    have hm := Window.chosen _ _ _ _ _ he
    have ht := z.exact.trans (Forces.both hf z.inside (d := b) a.val.property hm)
    match probe f g T d m m b (z.target*b⁻¹) z.target ht with
    | .inl bad => exact .proper bad
    | .inr (i,j) =>
      have hq := j.as_left
      have hu := new_target i.shift hq.2
      have hs := ht.trans (recenter f.support g.support i.identity hq.1 i.shift hq.2)
      exact .smaller D (Window.proper C _ h)
        ⟨m,_,hu,hs,i.lifts,j.lifts,i.order,j.order⟩

end Record

end Regular

end GI.Auxiliary.Common
