module

public import GIReduce.Bound.Height.Meeting.Slot

@[expose] public section

/-!
# The common ordinary query

Lift both input cosets to the independent cover and enlarge them
by the same computed denominator. The usual compression and inverse
numbering routines preserve both saturated sets exactly.
-/

noncomputable section

namespace GI.Faithful.Linked.Presented.Cuts

open GI.Height GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (T : x.Cuts)

theorem quotient_class : GammaHat d T.Target :=
  GammaHat.of_surjective T.quotient (QuotientGroup.mk'_surjective _) x.enlargement.classBound

variable [DecidableEq G] (A B : GeneratorCoset G)

abbrev saturated := Adjust.enlarge T.relations (A.project x.P.lift)

theorem kernel_eq : listGroup T.relations = T.quotient.ker :=
  T.generated.trans (QuotientGroup.ker_mk' _).symm

theorem full : T.quotient.ker ≤ listGroup (T.saturated A).generators := by
  rw [saturated,Adjust.enlarge,listGroup_append,T.kernel_eq]
  exact le_sup_right

def request : Internal d :=
  x.enlargement.internal T.quotient T.relations T.kernel_eq T.quotient_class
    (T.saturated A) (T.saturated B) (T.full A) (T.full B)

theorem request_size : (T.request A B).measure ≤ (s+n+2)^5 :=
  x.enlargement.internal_length _ _ _ _ _ _ _ _

theorem request_compact : (T.request A B).Compact :=
  x.enlargement.internal_compact _ _ _ _ _ _ _ _

def raw (r : (T.request A B).Reply) := x.enlargement.recover r

theorem raw_exact {r : (T.request A B).Reply} (hr : (T.request A B).Good r) :
    values (T.raw A B r) = (T.saturated A).solutions ∩ (T.saturated B).solutions :=
  x.enlargement.internal_recover T.quotient T.relations T.kernel_eq T.quotient_class
    _ _ (T.full A) (T.full B) _ hr

end GI.Faithful.Linked.Presented.Cuts
