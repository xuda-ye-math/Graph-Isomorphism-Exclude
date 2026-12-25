module

public import GITheory.LogSquared.Models.Dispatched
public import GITheory.LogSquared.Models.TrialBounds
public import GITheory.Group.Simple.Points

@[expose] public section

/-!
# One deterministic scan for all subsequent projective representations
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open _root_.CFSG.Open GI.Simple.ClassicalBridge

open PowerCode
variable [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] [DecidableEq T] {u : List T}

def Ready (hu : ∀ x, x ∈ u) (a : Answer u.length) : Prop :=
  have : Fact a.1.val.p.Prime := ⟨a.1.fits.2.1⟩
  have : NeZero a.1.val.a := ⟨Nat.ne_of_gt a.1.fits.2.2.1⟩
  let _ := build a.1.val.p a.1.val.a
  Verified u a.1 a.2 ∧ ScalarModel hu (elements a.1.val.p a.1.val.a) a.1.val a.2 ∧
    CrossLines T a.1.val.p

theorem scan_ready (c : CoverFacts) (main : GI.CFSG) (ha : ¬ GI.Simple.NaturalAlternating T)
    (hu : ∀ x, x ∈ u) (hun : u.length = Nat.card T) :
    match scan u with
    | none => Cheap T
    | some a => Ready hu a := by
  have h := scan_spec main ha hu hun
  cases he : scan u with
  | none => rwa [he] at h
  | some a =>
    rw [he] at h
    have : Fact a.1.val.p.Prime := ⟨a.1.fits.2.1⟩
    have : NeZero a.1.val.a := ⟨Nat.ne_of_gt a.1.fits.2.2.1⟩
    let _ := build a.1.val.p a.1.val.a
    have hv : Verified u a.1 a.2 := h
    exact ⟨hv,dispatched c main hu a.1.fits (elements a.1.val.p a.1.val.a)
      (size _ _) a.2 hv.1 hv.2.1⟩

omit [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] in
theorem Ready.cross {hu : ∀ x, x ∈ u} {a : Answer u.length} (h : Ready hu a) :
    CrossLines T a.1.val.p := h.2.2

variable {E K X : Type} [Field E] [Field K] [Algebra E K]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {J : Subgroup (MulAut T)} {Q : ProjectiveRight E J X}

omit [IsSimpleGroup T] [Group.IsPerfect T] in
theorem Ready.lines [IsAlgClosed K] {hu : ∀ x, x ∈ u} {a : Answer u.length}
    (h : Ready hu a) (hJ : GI.Simple.inner T ≤ J)
    (hp : (a.1.val.p : K) ≠ 0) (hi : Absolute K Q (innerAction hJ))
    (hd : 2 ≤ finrank E X) : HasLines Q := by
  classical
  obtain ⟨v,hv,_⟩ := full_spanning E X
  obtain ⟨forms,hf,_⟩ := full_spanning E (Dual E X)
  obtain ⟨s,hg,_⟩ := GI.RightAction.exists_short_generators J
  exact h.cross E K X hJ Q hp hi hd hv hf hg

end GI.LogSquared.Models

