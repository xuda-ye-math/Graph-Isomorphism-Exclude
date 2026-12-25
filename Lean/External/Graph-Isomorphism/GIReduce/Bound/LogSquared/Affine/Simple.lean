module

public import GIReduce.Bound.LogSquared.Affine.Reserve
public import GIReduce.Bound.LogSquared.Chief.Rate

@[expose] public section

/-!
# Returning from affine equations to ordinary transport

The principal branch uses one ordinary comparison. The translation
branch terminates locally. In the remaining branch all matrix entries
use the very same simple module and the original permutation source.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine
open GI.Vector.Affine GI.FiniteAlgebra Subgroup
variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}
open GI.LogSquaredBudget (domain domain_le coefficient sum product power constant)
variable {s k a b : ℕ}

structure Ordinary (d k : ℕ) where
  run {p s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (F : Frame.{0,0} p P d) : F.Envelope k s → Chief.FromCover F s →
    0 < F.dimension → F.action.Simple → ∀ v u, LinearAnswer F v u

def Rate (D : Ordinary d k) (a b : ℕ) : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (F : Frame.{0,0} p P d) (h : F.Envelope k s) (u : Chief.FromCover F s)
    (hn : 0 < F.dimension) (hi : F.action.Simple) (v y : F.V),
    (D.run F h u hn hi v y).charge ≤ LogSquaredBudget a b s d

variable [DecidableEq P] (main : CFSG) (K : Cyclic.Block)
    (L : ∀ v u, LinearAnswer N v u) (x : Job N) (hs : N.action.Simple)

def tail (hn : ¬ Principal N.action x.f) (z : x.Reply ⊕ x.Seed) : x.Reply × ℕ :=
  match z with
  | .inl y => (y,0)
  | .inr w =>
    let r := prepare w hs hn main
    (r.rows.reply L K hs hn,matrixCost r L K.fee)

theorem tail_bound (h : N.Envelope k s)
    (hl : ∀ v u, (L v u).charge ≤ LogSquaredBudget a b s d)
    (hn : ¬ Principal N.action x.f) (z : x.Reply ⊕ x.Seed) :
    (tail main K L x hs hn z).2 ≤
      LogSquaredBudget (matrixA k K.fee a) (matrixB k K.fee b) s d := by
  cases z with
  | inl => exact Nat.zero_le _
  | inr w => exact matrix_bound (prepare w hs hn main) L h K.fee hl

def simple : x.Reply × ℕ :=
  match he : x.origin with
  | some v =>
    let l := L v (x.target + v)
    (x.finish l.answer (l.exact.trans (x.linear_fiber he).symm),1+l.charge)
  | none =>
    let hn := x.origin_none he
    let z := x.first hs hn
    let y := tail main K L x hs hn z.out
    (y.1,1+(z.rounds+z.steps+y.2))

def leafA (k c a : ℕ) := max a (matrixA k c a)
def leafB (k c b : ℕ) := 1 + max b (39 + matrixB k c b + 1) + 1

theorem simple_bound (h : N.Envelope k s)
    (hl : ∀ v u, (L v u).charge ≤ LogSquaredBudget a b s d) :
    (simple main K L x hs).2 ≤
      LogSquaredBudget (leafA k K.fee a) (leafB k K.fee b) s d := by
  rw [simple]
  split
  next v _ =>
    have ht := sum (constant 1 s d) ((hl v (x.target+v)).trans (Chief.raise
      (le_max_left _ (matrixA k K.fee a)) (le_max_left _ (39+matrixB k K.fee b+1))))
    rw [Nat.zero_add] at ht
    exact ht
  next he =>
    let hn := x.origin_none he
    let z := x.first hs hn
    have hr := sum (search_bound h z) (tail_bound main K L x hs h hl hn z.out)
    rw [Nat.zero_add] at hr
    have ht := sum (constant 1 s d) (hr.trans (Chief.raise (le_max_right a _) (le_max_right b _)))
    rw [Nat.zero_add] at ht
    exact ht

variable (D : Ordinary d k)

def leaves : Irreducible d k where
  run x h u hn hi := simple main K (D.run _ h u hn hi) x hi

theorem priced (hd : Rate D a b) :
    Priced (leaves main K D) (leafA k K.fee a) (leafB k K.fee b) :=
  fun x h u hn hi => simple_bound main K _ x hi h (hd _ h u hn hi)

end GI.LogSquared.Affine
