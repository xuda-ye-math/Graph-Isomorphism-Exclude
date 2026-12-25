module

public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Cut

@[expose] public section

/-!
# Correct replay of the large-module reduction

The invariant concerns only leaves reached by the supplied service.
Their exactness rules out the invalid upper-coset branch. For each
reached simple leaf the caller supplies the local route and its trace.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.HeaderScale machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build

open GI.RAM GI.RAM.Formula GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.Faithful GI.Faithful.Inflated GI.Vector.Affine


open GI.Vector.Affine.Large

universe u

namespace Runtime

variable {d p s k b : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M N : GI.Vector.Affine.Frame.{0,0} p P d} {Q : Type u}
    (R : Runtime d s k Q)

def Verified {x : Job N} (Y : Plan M k s b x) : Prop :=
  N.points = M.points →
  ∀ (f : Service M k s) (path : Leaf M k s → List Q),
    (∀ q ∈ Y.tree.requests f, q.Good (f q) ∧
      (q.frame.points = M.points → R.Routes q.job (path q) (f q))) →
    R.Plays x ((Y.tree.requests f).flatMap path) (Y.tree.run f)

theorem join (x : Job N) (h : N.Bounds s) (ord : M.points.Nodup)
    (C : N.Cut) (hw : (d+2+Nat.clog 2 s)^k < N.bits)
    (he : N.select (Plan.positive hw) = .inl C)
    (U : Plan M k s b (x.quotient C)) (L : Plan.Next x C M k s b)
    (hu : R.Verified U) (hl : ∀ a ha hv, R.Verified (L a ha hv)) :
    R.Verified (Plan.join x C h U L) := by
  intro hp f path live
  have hn : N.points.Nodup := hp.symm ▸ ord
  simp only [Plan.join,Query.requests,Query.requests_bind,Query.run,Query.run_bind,
    List.flatMap_append] at live ⊢
  have first := hu hp f path (fun q hq => live q (List.mem_append_left _ hq))
  have ok := U.correct f (fun q hq => (live q (List.mem_append_left _ hq)).1)
  generalize U.tree.run f = r at live first ok ⊢
  rcases r with ⟨_ | a,short⟩
  · simp only [Plan.follow,Query.requests,Query.run,List.flatMap_nil,List.append_nil]
    exact R.failed x h hn C hw he rfl first
  · have eq : a.solutions = (x.quotient C).solutions := ok
    have hv := ((x.quotient C).valid_iff a).mpr eq.le
    simp only [Plan.follow,dite_eq_left hv,Query.requests_bind,Query.requests,List.append_nil,
      Query.run_bind,Query.run] at live ⊢
    have second := hl a (short a rfl) hv hp f path
      (fun q hq => live q (List.mem_append_right _ hq))
    exact R.success x h hn C hw he a eq rfl first hv second

theorem build (ha : (R.A d R.hd).Priced b) (ord : M.points.Nodup)
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (x : Job N) (h : N.Bounds s) (source : M.Source N) :
    R.Verified (Large.build (R.A d R.hd) ha x h source) := by
  rw [Large.build]
  by_cases hs : N.bits ≤ (d+2+Nat.clog 2 s)^k
  · rw [dite_eq_left hs]
    intro hp f path live
    exact R.small x h (hp.symm ▸ ord) hs
  rw [dite_eq_right hs]
  dsimp only
  have hw := lt_of_not_ge hs
  cases he : N.select (Plan.positive hw) with
  | inr hi =>
    intro hp f path live
    let q : Leaf M k s := ⟨N,source,x,h,Plan.positive hw,hi.down,hw⟩
    have good := live q (List.mem_cons_self ..)
    change R.Plays x ([q].flatMap path) (N.clip (f q))
    rw [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact R.simple x h (hp.symm ▸ ord) hw hi.down he _ _ good.1 (good.2 hp)
  | inl C =>
    apply R.join x h ord C hw he
    · exact build ha ord (x.quotient C) (h.upper C) (source.upper C)
    · intro a hl hv
      exact build ha ord (x.checkedResidual C a hv) (h.lower C a.generators hl)
        (source.lower C a.generators)
termination_by N.dimension
decreasing_by
  · exact C.upper_lt
  · exact C.lower_lt

end Runtime

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
