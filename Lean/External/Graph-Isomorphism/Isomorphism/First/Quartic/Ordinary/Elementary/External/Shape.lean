module

public import Isomorphism.SingleExponential.Ordinary.Timing
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Wide
public import GIReduce.Bound.Ordinary.Elementary.Simple

@[expose] public section

/-!
# The three continuations of a wide equation

Each equation below preserves the outer charge and identifies the
whole query. In particular it fixes the ordered list of requests even
when some answer values are arbitrary.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Available

open GI.Bound GI.Tables GI.Vector.Affine.Job

variable {d p a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d}
    {F : Frame j} {hd : 5 ≤ d} {c : Rules} {r : Rates}
    (hg : GammaHat d N.G) (hz : N.Bounds (j.single hd).measure)
    (ht : Nat.clog 2 (Nat.card N.G) ≤ F.topLog)
    (H : Matching.Support c r extent j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a) (hs : N.action.Simple)
    (A : N.VectorPair → Query (fun u : F.Request c => u.val.Reply) N.Raw)
    (x : GI.Vector.Affine.Job N) (hw : x.WideOrbit (cap j hd))

def vectors (v : N.V) (hv : x.origin = some v) : N.VectorPair :=
  let h := hw.moving cap_pos v hv
  ⟨v,x.target+v,h.1,h.2⟩

theorem simple_linear (v : N.V) (hv : x.origin = some v) :
    simple hg hz ht H T h hs A x =
      .charge (scanFee x (x.screen (cap j hd) hs)) (A (vectors x hw v hv)) := by
  unfold simple
  apply congrArg (Query.charge _)
  simp only [GI.Vector.Affine.Job.screen,hw.probe_eq]
  split
  · rename_i w he
    have e := Option.some.inj (he.symm.trans hv)
    subst w
    rfl
  · rename_i he
    exact (Option.some_ne_none _ (hv.symm.trans he)).elim

include hw

variable (hn : x.origin = none)

theorem simple_done (z : x.Reply) (hz' : (x.first hs (x.origin_none hn)).out = .inl z) :
    simple hg hz ht H T h hs A x =
      .charge (scanFee x (x.screen (cap j hd) hs)) (.done z.answer) := by
  unfold simple
  apply congrArg (Query.charge _)
  simp only [GI.Vector.Affine.Job.screen,hw.probe_eq]
  split
  · rename_i _ he
    exact (Option.some_ne_none _ (he.symm.trans hn)).elim
  · rw [hz']
    rfl

theorem simple_seed (w : x.Seed) (hw' : (x.first hs (x.origin_none hn)).out = .inr w) :
    simple hg hz ht H T h hs A x =
      .charge (scanFee x (x.screen (cap j hd) hs))
        (perfect hg hz ht H T h hs (x.origin_none hn) w) := by
  unfold simple
  apply congrArg (Query.charge _)
  simp only [GI.Vector.Affine.Job.screen,hw.probe_eq]
  split
  · rename_i _ he
    exact (Option.some_ne_none _ (he.symm.trans hn)).elim
  · rw [hw']
    rfl

end GI.Faithful.Ordinary.Elementary.Available
