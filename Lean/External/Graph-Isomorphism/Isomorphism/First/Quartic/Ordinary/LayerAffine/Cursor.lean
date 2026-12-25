module

public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Data
public import Isomorphism.First.Quartic.Ordinary.Layers.Engine

@[expose] public section

/-!
# Positions in the ordinary abelian series

A position stores the section still to be visited. Every strict step
raises the rank of its lower slice. Continuing beyond the final slice
leaves both the trace and the returned pair unchanged.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine

open GI.RAM GI.Faithful GI.Faithful.Layer GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Elementary
open scoped List IsMulCommutative GI.Faithful.Layer.Slice

structure Cursor (x : Input) where
  B : Slice x.j.base
  above : x.j.cover.denominator ≤ B.group
  series : Series x.F.leftover B

namespace Cursor

variable {k b : ℕ} {x : Input}

def root (x : Input) : Cursor x :=
  ⟨x.F.partSlice (some false),x.F.leftover_full,x.F.abelianSeries⟩

def next : Cursor x → Cursor x
  | ⟨_,h,.next w _ tail⟩ => ⟨w.upper,h.trans w.strict.le,tail⟩
  | q => q

variable (q : Cursor x)

def seek (n : ℕ) := next^[n] q

theorem zero : q.seek 0 = q := rfl

theorem succ (n : ℕ) : q.seek (n+1) = (q.seek n).next := Function.iterate_succ_apply' ..

def Built := ∃ (h : q.B.group ≤ x.F.leftover.group) (hs : Group.IsSolvable (q.B.factor x.F.leftover)),
  q.series = Series.build q.B x.F.leftover h hs

theorem built (x : Input) : (root x).Built := by
  have : IsMulCommutative ((x.F.partSlice (some false)).factor x.F.leftover) :=
    x.F.leftover_abelian
  have hs : Group.IsSolvable ((x.F.partSlice (some false)).factor x.F.leftover) :=
    inferInstance
  exact ⟨x.F.leftover_above,hs,rfl⟩

theorem Built.next {q : Cursor x} (h : q.Built) : q.next.Built := by
  rcases q with ⟨B,hb,p⟩
  have hold := h
  obtain ⟨h,hs,hp⟩ := h
  change p = Series.build B x.F.leftover h hs at hp
  rw [Series.build] at hp
  split at hp
  · rw [hp] at hold ⊢
    exact hold
  · rename_i he
    rw [hp]
    let w := B.search x.F.leftover (lt_of_le_not_ge h he)
    exact ⟨w.small,Series.above hs w.strict.le,rfl⟩

theorem Built.seek {q : Cursor x} (h : q.Built) (n : ℕ) : (q.seek n).Built := by
  induction n with
  | zero => exact h
  | succ n ih => rw [succ]; exact ih.next

variable (A : Solver k) (ha : Priced A b) (z : x.sample.t.Pairs)

def walk := Series.walk x.ht x.F.leftover_inside (A x.d x.hd) (ha x.d x.hd) z q.above q.series

def send : Cursor x → x.sample.t.Pairs → Elementary.Call.Tree x.F x.hd k x.sample.t.Pairs
  | ⟨_,_,.done _⟩,y => .done y
  | ⟨_,hb,.next w _v _⟩,y =>
    Elementary.Call.send (v := _v) x.ht hb (w.small.trans x.F.leftover_inside) (A x.d x.hd) (ha x.d x.hd) y

variable (f : Answers x k)

theorem decompose :
    let y := (q.next.walk A ha z).run f
    (q.walk A ha z).requests f =
      (q.next.walk A ha z).requests f ++ (send A ha q y).requests f ∧
    (q.walk A ha z).run f = (send A ha q y).run f := by
  rcases q with ⟨B,hb,p⟩
  cases p with
  | done => exact ⟨rfl,rfl⟩
  | next w v tail =>
    simp only [walk,Series.walk,Query.requests,Query.run,Query.requests_bind,Query.run_bind]
    exact ⟨rfl,rfl⟩

theorem finish (n : ℕ) (hn : q.series.rounds ≤ n) :
    ((q.seek n).walk A ha z).requests f = [] ∧ ((q.seek n).walk A ha z).run f = z := by
  induction n generalizing q with
  | zero =>
    rcases q with ⟨B,hb,p⟩
    cases p with
    | done => exact ⟨rfl,rfl⟩
    | next => simp [Series.rounds] at hn
  | succ n ih =>
    rw [seek,Function.iterate_succ_apply]
    rcases q with ⟨B,hb,p⟩
    cases p with
    | done =>
      rw [Function.iterate_fixed (by rfl)]
      exact ⟨rfl,rfl⟩
    | next w v p =>
      exact ih ⟨w.upper,hb.trans w.strict.le,p⟩ (Nat.le_of_succ_le_succ hn)

theorem limit : q.series.rounds ≤ x.j.degree^2 :=
  (Nat.le_add_right _ _).trans (q.series.length.trans x.F.leftover.rank_bound)

theorem sub (n : ℕ) : ((q.seek n).walk A ha z).requests f <+: (q.walk A ha z).requests f := by
  induction n with
  | zero => exact List.prefix_refl _
  | succ n ih =>
    rw [succ]
    apply List.IsPrefix.trans _ ih
    exact ⟨_, (decompose (q.seek n) A ha z f).1.symm⟩

end Cursor
end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine
