module

public import GIReduce.Bound.Height.Supported.Schedule
public import GITheory.Group.Height.Alignment.Quotient
public import GIReduce.Bound.Ordinary.Enlarge.Frame

@[expose] public section

/-!
# The internal request on a late restoration quotient

The independent cover and its permutation degree are unchanged.
Only the denominator and its generator list differ from a first
restoration. Both input cosets are saturated before invoking the
ordinary intersection algorithm.
-/

noncomputable section

namespace GI.Faithful.Linked.Presented

open GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    (x : Presented d m s k n G Q)

structure Late (Φ : ℝ) where
  schedule : Schedule x.P Φ
  relations : List x.P.hull
  generated : listGroup relations = schedule.denominator

namespace Late

variable {x} {Φ : ℝ} (L : x.Late Φ) (z : GeneratorCoset x.P.hull)

abbrev saturated := Adjust.enlarge L.relations z

theorem kernel_eq : listGroup L.relations = L.schedule.quotient.ker :=
  L.generated.trans (QuotientGroup.ker_mk' _).symm

theorem full : L.schedule.quotient.ker ≤ listGroup (L.saturated z).generators := by
  rw [saturated,Adjust.enlarge,listGroup_append,L.kernel_eq]
  exact le_sup_right

theorem quotient_class : GammaHat d L.schedule.Restored :=
  GammaHat.of_surjective L.schedule.quotient (QuotientGroup.mk'_surjective _)
    x.enlargement.classBound

def request : Internal d :=
  x.enlargement.internal L.schedule.quotient L.relations L.kernel_eq L.quotient_class
    (L.saturated z) (L.saturated x.old) (L.full z) (L.full x.old)

theorem request_size : (L.request z).measure ≤ (s+n+2)^5 :=
  x.enlargement.internal_length _ _ _ _ _ _ _ _

theorem request_compact : (L.request z).Compact :=
  x.enlargement.internal_compact _ _ _ _ _ _ _ _

def raw (r : (L.request z).Reply) := x.enlargement.recover r

theorem raw_exact {r : (L.request z).Reply} (hr : (L.request z).Good r) :
    values (L.raw z r) = (L.saturated z).solutions ∩ (L.saturated x.old).solutions :=
  x.enlargement.internal_recover L.schedule.quotient L.relations L.kernel_eq L.quotient_class
    _ _ (L.full z) (L.full x.old) _ hr

theorem raw_length {r : (L.request z).Reply} (hr : (L.request z).Good r)
    {v : GeneratorCoset x.P.hull} (hv : L.raw z r = some v) : v.generators.length ≤ (s+n)^2 :=
  x.enlargement.internal_short L.schedule.quotient L.relations L.kernel_eq L.quotient_class
    _ _ (L.full z) (L.full x.old) _ hr _ hv

end Late

end GI.Faithful.Linked.Presented
