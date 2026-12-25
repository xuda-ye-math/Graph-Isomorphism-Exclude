module

public import GIReduce.Vector.Affine.SingleExponential.Policy
public import GIReduce.Bound.Ordinary.Elementary.Allowance
public import GIReduce.Bound.Ordinary.Elementary.Reply

@[expose] public section

/-!
# Nonprincipal transport in an available top

The selected table is built on the actual numbered cover.
Each row gives a cell in the same faithful action as the input. A single invocation
therefore handles all components and retains the correlations among
them. The only outgoing questions have the original ordinary form.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Available

open GI.Bound GI.Tables GI.Vector.Affine.Job
open GI.Vector.Homogeneous.Terminal.Nonprincipal

variable {d p a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {x : GI.Vector.Affine.Job N}
    {j : Internal d} {F : Frame j} {hd : 5 ≤ d} {c : Rules} {r : Rates}
    (hg : GammaHat d N.G) (hz : N.Bounds (j.single hd).measure)
    (ht : Nat.clog 2 (Nat.card N.G) ≤ F.topLog)
    (H : Matching.Support c r extent j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a) (hs : N.action.Simple)
    (hn : ¬ GI.Vector.Affine.Principal N.action x.f) (w : x.Seed)

variable [method : Seed.Policy d]

def perfect : Query (fun u : F.Request c => u.val.Reply) N.Raw :=
  let _ := h
  .charge (OrbitSolver.directFee (j.single hd).measure) <|
    run hg hz (w.selected_small hs hn hz) ht H T

variable (f : ∀ u : F.Request c, u.val.Reply)

theorem perfect_good (hT : T.Correct) (hp : T.Priced)
    (hf : ∀ u ∈ (perfect hg hz ht H T h hs hn w).requests f, u.val.Good (f u)) :
    x.Good ((perfect hg hz ht H T h hs hn w).run f) :=
  w.selected_good hs hn
    (correct hg hz (w.selected_small hs hn hz) ht H T f hT hp hf)

def perfectWork (a : ℕ) (r : Rates) :=
  (Perfect.raise ⟨1,13⟩ (12 + Seed.pairPower a)).plus (work r)

theorem perfect_priced (hp : T.Priced) :
    (perfect hg hz ht H T h hs hn w).localCost f ≤
      (perfectWork a r).eval (Scales.mk d).F j.measure ∧
    ((perfect hg hz ht H T h hs hn w).requests f).length ≤
      (calls r).eval (Scales.mk d).P j.measure := by
  obtain ⟨h₁,h₂⟩ := priced hg hz (w.selected_small hs hn hz) ht H T f hp
  refine ⟨?_,h₂⟩
  rw [perfect,Query.localCost]
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  rw [Perfect.raise_eval,Monomial.eval,pow_one]
  exact Nat.add_le_add ((OrbitSolver.direct_price (d := d) a hz.large).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (j.single_size hd)) _)) h₁

end GI.Faithful.Ordinary.Elementary.Available
