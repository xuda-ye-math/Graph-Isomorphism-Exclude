module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.TopService.Promote
public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.ReachedAdapter

@[expose] public section

/-!
# Every external question of the top algorithm has small index

A compatible table keeps the group of its numbered input in the top
of each outgoing short request. The subgroup on the last restriction
has no larger order. Both facts hold before any reply is validated.
-/

namespace GI.Faithful.Ordinary.Frame.Raised.TopService.Confined

open GI.Bound GI.Tables GI.Faithful.Ordinary.Elementary
open GI.Faithful.Ordinary.TopPrincipal GI.Vector.Affine.Frame.Coordinate

variable {d p s a b : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {q : Rules} {r : Rates} (T : Tables.Reduction r d)

theorem table {G : Type} [Group G] {L : Numbered d s G} {t : Tables.Input G}
    (h : Table.Limits F q r L t) (ht : Nat.clog 2 (Nat.card G) ≤ F.topLog) :
    Confined (Table.run T h) := by
  apply Confined.substitute
  intro w
  unfold Table.convert
  split
  · exact ⟨(Table.index L w.val).le.trans ht, fun _ => True.intro⟩
  trivial

variable [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (hg : GammaHat d N.G) (hz : N.Bounds (j.single hd).measure)
    (ht : Nat.clog 2 (Nat.card N.G) ≤ F.topLog)
    (H : Matching.Support q r Available.extent j)
    (aut : Simple.ExceptionalAut.{0} d a) (hs : N.action.Simple)

theorem grid (C : N.Restriction) (M : C.Grid) :
    Confined (TopPrincipal.finish hg hz ht H T C M) := by
  unfold TopPrincipal.finish
  split
  · exact (table T _ ht).bind (fun _ => True.intro)
  trivial

theorem coordinate (hm : N.dimension ≤ j.measure^2)
    (U : Matching.Support q r (Matching.extent a) j) (E : Engine N b) (y : N.VectorPair) :
    Confined (Fourth.run hg hz hm ht hs U T E y) := by
  unfold Fourth.run
  rw [Confined]
  exact (table T _ ht).bind (fun _ => True.intro)

theorem principal (L : ℕ) (y : N.VectorPair)
    (A : Last F q (reached aut hs L y.positive).last) (ha : ∀ z, Confined (A z)) :
    Confined (principalAt hg hz ht H T aut hs L y A) := by
  unfold principalAt
  rw [Confined]
  apply Confined.bind (Confined.substitute _ ha)
  intro M
  exact (grid T hg hz ht H _ M).bind (fun _ => True.intro)

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

theorem simple (A : N.VectorPair → F.ShortProgram q N.Raw)
    (ha : ∀ y, Confined (A y)) (x : GI.Vector.Affine.Job N) :
    Confined (Available.simple hg hz ht H T aut hs A x) := by
  unfold Available.simple
  rw [Confined]
  unfold Available.decideCase
  cases (x.screen (cap j hd) hs).out with
  | inl => trivial
  | inr z =>
    obtain ⟨w, hw⟩ := z
    cases w with
    | linear => exact ha _
    | perfect =>
      unfold Available.perfect
      rw [Confined]
      exact table T _ ht

end GI.Faithful.Ordinary.Frame.Raised.TopService.Confined
