module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Elementary.Interval
public import GIReduce.Bound.Ordinary.Elementary.Points
public import GIReduce.Bound.Ordinary.Elementary.Witness

@[expose] public section

/-!
# Constituent control on every executed abelian call

An active request has a nonempty computed set of supporting slots
for each type. Every one of these slots supports the section and
order inequalities. The height estimate additionally uses the
classification and outer-automorphism bounds.
-/

namespace GI.Faithful.Ordinary.Elementary

open GI.Faithful.Layer GI.Faithful.Inflated GI.Abelian.Types GI.Height
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k b : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}

namespace Call

variable (x : Call F hd k) (ha : ¬ x.request.task.topOnly F)
    (a : x.request.task.Label F) (i : Fin F.m)

attribute [local instance] Task.finiteImage

structure Supports : Prop where
  chosen : i ∈ x.request.task.supporters F ha a
  section_image : IsSection (F.Upper i) (image a)
  quota : x.lower.characteristic x.upper ^ degree a * Nat.card (image a) ≤
    Nat.card (x.request.task.Below F i)
  smaller : Nat.card (image a) < Nat.card (F.Part i)
  drop : GI.CFSG.Factors → OuterBudget.EstimatesAt GI.CFSG.Scale.floor →
    height (image a) ≤ height (F.Part i) - 1

theorem supports (hx : x.Inside (F.partSlice (some false)) F.leftover)
    (hi : i ∈ x.request.task.supporters F ha a) : x.Supports ha a i := by
  let q := x.request.task
  have h := q.occurs F ha a x.inside i hi
  exact ⟨hi,q.witness_section F hx.1 hx.2 a i h,q.image_quota F a i h,
    q.image_strict F a i h,q.witness_drop F hx.1 hx.2 a i h⟩

theorem has_support (hx : x.Inside (F.partSlice (some false)) F.leftover) :
    ∃ i, x.Supports ha a i := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (x.request.task.weight F ha a 1).1
  exact ⟨i,x.supports ha a i hx hi⟩

end Call

theorem actual (he : F.Exact) (A : AffineSolver d k) (hp : A.Priced b)
    (z : (j.single hd).Pairs) (f : Call.Answers F hd k) (x : Call F hd k)
    (hx : x ∈ (F.abelianPairs he hd A hp z).requests f)
    (ha : ¬ x.request.task.topOnly F) (a : x.request.task.Label F) :
    ∃ i, x.Supports ha a i :=
  x.has_support ha a (abelian_inside he A hp z f x hx)

end GI.Faithful.Ordinary.Elementary
