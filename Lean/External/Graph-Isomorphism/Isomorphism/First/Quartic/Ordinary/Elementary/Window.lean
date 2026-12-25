module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Regular.Layers

@[expose] public section

/-!
# The two affine windows on the actual ticket

A window determines the ambient frame and both raised continuations.
Liveness records the precise original structural request. In particular
no interval hypothesis is required for unreached jobs.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

open GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Frame.Enumeration

structure Window (a : Site) where
  u : Internal a.d
  F : Frame u
  exact : F.Exact
  entry : a.y.frame.Entry F
  scope : a.R.Raised F (OrbitSolver.domain a.t) a.t.depth
  edges : ∀ x : F.Equation a.hd a.k,
    x.Inside → LinearSolver.Edges (b := a.e) (P := a.y.frame) x

variable {a : Site}

namespace Window

def direct (a : Site) : Window a where
  u := a.y.job
  F := a.y.frame
  exact := a.y.exact
  entry := a.y.frame.direct_entry
  scope := (a.S.scope a.h.paths a.y).after a.y.frame.selfScope
  edges x hx := x.linear_edges hx a.S.models a.S.estimates a.y.exact

def copied (a : Site) (z : GeneratorCoset a.y.frame.Fiber) : Window a where
  u := a.y.frame.originalPair z
  F := a.y.frame.originalFrame z
  exact := a.y.frame.original_top a.y.exact z
  entry := a.y.frame.duplicate_entry z
  scope := (a.S.scope a.h.paths a.y).after (a.y.frame.copyScope z)
  edges := Equation.linear_copy_edges a.S.models a.S.estimates a.y.exact z

variable (x : Window a)

abbrev Question := Elementary.Call x.F a.hd a.k

def top := raisedTop a.h a.T x.exact x.scope

def active (e : x.F.Equation a.hd a.k) :=
  equation a.S a.h.toCoverage a.y a.go a.L.linear a.L.orbit x.entry x.exact x.scope e (x.edges e)

def fragment (q : x.Question) := x.top.resolve x.active q

end Window

inductive Live : (x : Window a) → x.Question → Prop
  | direct (q : Elementary.Call a.y.frame a.hd a.k)
      (hq : Remaining.direct (.affine q) ∈ a.path) : Live (.direct a) q
  | copy (z : GeneratorCoset a.y.frame.Fiber)
      (q : Elementary.Call (a.y.frame.originalFrame z) a.hd a.k)
      (hq : Remaining.double z (.affine q) ∈ a.path) : Live (.copied a z) q

variable {x : Window a} {q : x.Question} (h : Live x q)
include h

theorem Live.inside : q.Inside (x.F.partSlice (some false)) x.F.leftover := by
  cases h with
  | direct y hy => exact a.used (.direct (.affine y)) hy
  | copy z y hy => exact a.used (.double z (.affine y)) hy

theorem Live.cost : (x.fragment q).body.localCost a.f ≤ a.cost := by
  cases h with
  | direct y hy => exact a.amount_le (.direct (.affine y)) hy
  | copy z y hy => exact a.amount_le (.double z (.affine y)) hy

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
