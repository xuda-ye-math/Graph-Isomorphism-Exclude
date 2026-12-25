module

public import GIReduce.Bound.Ordinary.Elementary.Perform
public import GIReduce.Bound.Ordinary.Elementary.Points

@[expose] public section

/-!
# Elimination of the top-only service on small tops

A wide orbit forces the order of any group carrying the equation
to exceed the cap. In particular on a trivial top every remaining
question has a nontrivial local image. The two possible answers
both live in the original permutation cover.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary

open GI.Faithful.Layer GI.Vector.Affine GI.FiniteAlgebra
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Ordinary.Frame j}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]

namespace Task

variable (q : Task B U k)

theorem no_top (he : F.Exact) (ht : 2^F.topLog ≤ cap j hd)
    (h : q.leaf.job.WideOrbit (cap j hd)) (t : q.leaf.job.Through (q.top F)) : False :=
  (q.top_input F t h).2.2.2.not_ge (((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
    (q.top_size F he)).trans ht)

theorem whole_gamma : q.Γ (whole j) = ⊤ := by
  rw [show q.Γ (whole j) = _ from q.gamma_generated (whole j)]
  exact le_antisymm le_top fun _ _ => rfl

theorem whole_local : q.localImage (whole j) = ⊤ := by
  rw [localImage,← q.gamma_generated,show listGroup (q.gamma (whole j)) = ⊤ from q.whole_gamma,
    Subgroup.map_top,MonoidHom.range_eq_top.mpr q.leaf.frame.action.left.rangeRestrict_surjective]

end Task

theorem whole_small : 2^(whole j).topLog ≤ cap j hd := by
  rw [whole_top,pow_zero]
  exact cap_pos

namespace Request

variable (x : Request F B U k) (he : F.Exact) (ht : 2^F.topLog ≤ cap j hd)

def active : x.task.leaf.job.Shape × PLift (¬ x.task.topOnly F) :=
  match x.branch with
  | .top t => (x.task.no_top he ht x.large t).elim
  | .active z ha => ⟨z,⟨ha⟩⟩

def answer (a : x.task.Reply) : x.Reply :=
  match (motive := (w : Branch x.task F) → w.Reply) x.branch with
  | .top t => (x.task.no_top he ht x.large t).elim
  | .active _ _ => a

theorem answer_good (a : x.task.Reply) (ha : x.task.Good a) :
    x.Good (x.answer he ht a) := by
  obtain ⟨q,h,w⟩ := x
  cases w with
  | top t => exact (q.no_top he ht h t).elim
  | active _ _ => exact ha

end Request

end GI.Faithful.Ordinary.Elementary
