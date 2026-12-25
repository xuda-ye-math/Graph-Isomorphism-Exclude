module

public import Isomorphism.First.Quartic.Ordinary.Regular.Controller

@[expose] public section

/-!
# Compiling a top routine with only external questions

A confined top equation cannot invoke a recursive mixed child. Its
routine sees an untagged question and an untagged response. Substituting
the three-step submission block implements the shared channel and turns
each question into one external event, even for an arbitrary saved word.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

open GI.RAM GI.RAM.OrdinaryControl GI.Tasks
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

universe u v

variable {B : Branch.{u,v,0}} {Q : Type} {R : Q → Type}
    (W : Wire B R) (P : B.Program R) (f : ∀ z, R z) (x : B.Node)
    (m d : ℕ) (r : Routine) (input output : Bits) (qs : List Q) (limit N : ℕ)

def ConfinedRun : Prop :=
  ∀ w : Bits, w.length ≤ limit →
    ∃ n, Eval (schedule m d W.question (fun q => W.answer q (f q))) r.code
      (held input w) (held output w) qs n ∧ n ≤ r.fee N

def submitter : Routine where
  code := r.code.substitute submit
  A := r.A * 4
  b := r.b

variable {W f m d r input output qs limit N}

theorem ConfinedRun.execute (h : ConfinedRun W f m d r input output qs limit N) :
    Run W P f x m d (submitter r).code input output [] qs limit ((submitter r).fee N) := by
  let send : Q → List (Wire.Label B Q x) := fun q => [.inr q]
  refine ⟨qs.flatMap send,?_,?_,?_⟩
  · clear h
    induction qs with
    | nil => rfl
    | cons q qs ih => exact ih
  · clear h
    induction qs with
    | nil => rfl
    | cons q qs ih => exact congrArg (q :: ·) ih
  intro w hw
  obtain ⟨n,hr,hn⟩ := h w hw
  have arm : ∀ q ∈ qs, ∀ v : Bits, ∃ j,
      Eval (W.channel P f x m d) submit (held (W.question q) v) (held (W.answer q (f q)) v)
        (send q) j ∧ j ≤ 3 := by
    intro q _ v
    exact ⟨3,submit_run (C := W.channel P f x m d) (v := W.question q)
      (r := W.answer q (f q)) rfl rfl (Sum.inr q) v rfl rfl,le_rfl⟩
  have cap : n*(3+1) ≤ (submitter r).fee N := by
    change n*4 ≤ r.A * 4 * N^r.b
    rw [Nat.mul_right_comm r.A]
    exact Nat.mul_le_mul_right _ hn
  obtain ⟨t,ht,price⟩ := hr.substitute (D := W.channel P f x m d) (B := 3) (sub := submit)
    rfl (witness m d) send (fun q hq v _ => by
      obtain ⟨j,hj,hb⟩ := arm q hq v
      rw [held_eq,held_eq] at hj
      exact ⟨j,hj,hb⟩)
  exact ⟨t,ht,price.trans cap⟩

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
