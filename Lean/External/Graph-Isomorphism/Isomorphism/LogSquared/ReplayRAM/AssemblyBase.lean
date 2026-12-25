module

public import Isomorphism.LogSquared.ReplayRAM.SpliceList
public import Isomorphism.LogSquared.WideRAM.Driver
public import GIReduce.Bound.LogSquared.Composition

@[expose] public section

/-! # A common second pass for all priced faithful cuts -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide
open GI.LogSquared.Wide.Wire (Family Projections Projector Responses WholeJob Site Phase)

structure Assembly (c : Rules) (w e : ℕ) where
  family : Family c w
  proj : Projections c w
  leaf : Direct (cutoff (params c w e).domains)
  T : ∀ d, 5 ≤ d → Enumeration.Passes (params c w e) d
  whole_eq : ∀ d hd j, (T d hd).whole j =
    round (family.use d hd) hd e (proj.use d hd) (proj.correct d hd) j
  valid : ∀ d hd, (T d hd).Correct
  a : ℕ
  b : ℕ
  r : ℕ
  u : ℕ
  l : ℕ
  m : ℕ
  n : ℕ
  cost : ∀ d hd, Pass.Priced (T d hd) a b r u l m n

namespace Assembly

variable {c : Rules} {w e : ℕ} (S : Assembly c w e)

def source : Source where
  p := params c w e
  base := S.leaf
  expand d hd := Pass.join (S.T d hd) hd
  a := Pass.workA (params c w e) S.a S.l S.m
  b := Pass.workB (params c w e) S.b S.r S.m
  m := S.r + S.u*S.n
  valid d hd := Pass.correct _ hd (S.valid d hd)
  prices d hd := Pass.priced _ hd (S.cost d hd)

def f : Responses := S.source.fixed.answers

theorem good (d : ℕ) (hd : 5 ≤ d) (j : Faithful.Input d) : j.Good (S.f d hd j) :=
  S.source.fixed.correct d hd j

end Assembly

end GI.LogSquared.Replay
end
