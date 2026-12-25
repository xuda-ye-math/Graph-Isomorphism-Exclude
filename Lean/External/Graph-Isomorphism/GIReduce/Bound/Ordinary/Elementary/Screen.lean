module

public import GIReduce.Bound.Ordinary.Elementary.Shape

@[expose] public section

/-!
# Screening a simple affine equation

The first two bounded orbit searches never expand a previously
oversized list. The origin test counts row operations. If necessary,
a search follows at most a squared degree in chief steps. The result
is either a certified reply or a typed residual problem.
-/

namespace GI.Vector.Affine

open GI.Tables.Bounded GI.FiniteAlgebra

namespace Orbit

variable {G X : Type} [Group G] [DecidableEq X] (ρ : RightAction G X)
    (x : X) (s : List G) (c : ℕ)

/-- Number of candidate words passed to pruning in the capped traversal. -/
def visits : ℕ → List G → ℕ
  | 0, _ => 0
  | n+1, R =>
    let T := expandOnce ρ x s R
    (Sift.expand s R).length +
      if T.length ≤ R.length then 0
      else if T.length ≤ c then visits n T
      else 0

theorem visits_bound (n : ℕ) (R : List G) (h : R.length ≤ c + 1) :
    visits ρ x s c n R ≤ n * ((c+1) * (1+2*s.length)) := by
  induction n generalizing R with
  | zero => rw [visits,Nat.zero_mul]
  | succ n ih =>
    rw [visits,Sift.expand_length,Nat.succ_mul n,Nat.add_comm _ ((c+1) * _)]
    refine Nat.add_le_add (Nat.mul_le_mul_right _ h) ?_
    split
    · exact Nat.zero_le _
    split
    · rename_i ht
      exact ih _ (Nat.le_succ_of_le ht)
    · exact Nat.zero_le _

end Orbit

namespace Job

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (x : Job N) (c : ℕ)

def probes :=
  let _ := N.coords.decEq
  Orbit.visits x.motion 0 N.gens c c [1] + Orbit.visits x.motion x.target N.gens c c [1]

omit [DecidableEq P] in
theorem probes_bound :
    x.probes c ≤ 2 * (c * ((c+1) * (1+2*N.gens.length))) := by
  let _ := N.coords.decEq
  rw [two_mul]
  exact Nat.add_le_add (Orbit.visits_bound _ _ _ _ _ _ (Nat.succ_le_succ (Nat.zero_le _)))
    (Orbit.visits_bound _ _ _ _ _ _ (Nat.succ_le_succ (Nat.zero_le _)))

structure Screen where
  out : x.Reply ⊕ (x.Shape × PLift (x.WideOrbit c))
  rounds : ℕ
  sections : ℕ
  length : rounds ≤ Fintype.card P ^ 2
  bound : sections ≤ rounds * (Fintype.card P ^ 2 + 1)

def screen (hs : N.action.Simple) : x.Screen c := by
  match x.probe c with
  | .inl a => exact ⟨.inl a,0,0,Nat.zero_le _,Nat.zero_le _⟩
  | .inr h =>
    match he : x.origin with
    | some v => exact ⟨.inr (.linear v he,h),0,0,Nat.zero_le _,Nat.zero_le _⟩
    | none =>
      let hn := x.origin_none he
      let a := x.first hs hn
      exact ⟨a.out.map id (fun w => (.perfect w hn,h)),a.rounds,a.steps,a.length,a.bound⟩

end Job
end GI.Vector.Affine
