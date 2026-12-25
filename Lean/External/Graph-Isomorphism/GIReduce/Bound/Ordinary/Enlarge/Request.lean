module

public import GIReduce.Bound.Ordinary.Enlarge.Generation
public import GIReduce.Bound.Ordinary.Quotient
public import GITheory.Bound.Cyclic.Paired

@[expose] public section

/-!
# A restoration request over the independent enlargement

Saturate both cosets by the independently available old actions.
The internal problem therefore uses their full inverse images. Its
permutation degree is the top degree plus the original point degree.
-/

namespace GI.Faithful.Linked.Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)
    (z : GeneratorCoset x.P.hull)

def old : GeneratorCoset x.P.hull := ⟨x.lifts,1⟩

theorem old_eq : x.old.solutions = (x.P.lift.range : Set x.P.hull) := by
  ext g
  rw [old,GeneratorCoset.solutions,mem_rightSet,inv_one,mul_one,lifts,listGroup_map,
    x.generated,Subgroup.map_top]
  rfl

abbrev saturated := Adjust.enlarge x.relations z

theorem kernel_eq : listGroup x.relations = x.P.quotient.ker :=
  x.relations_eq.trans (QuotientGroup.ker_mk' _).symm

theorem full : x.P.quotient.ker ≤ listGroup (x.saturated z).generators := by
  rw [saturated,Adjust.enlarge,listGroup_append,x.kernel_eq]
  exact le_sup_right

theorem quotient_class : GammaHat d (x.P.hull ⧸ x.P.denominator) :=
  GammaHat.of_surjective x.P.quotient (QuotientGroup.mk'_surjective _) x.enlargement.classBound

def request : Internal d :=
  x.enlargement.internal x.P.quotient x.relations x.kernel_eq x.quotient_class
    (x.saturated z) (x.saturated x.old) (x.full z) (x.full x.old)

theorem request_size : (x.request z).measure ≤ (s+n+2)^5 :=
  x.enlargement.internal_length _ _ _ _ _ _ _ _

theorem request_compact : (x.request z).Compact :=
  x.enlargement.internal_compact _ _ _ _ _ _ _ _

def raw (r : (x.request z).Reply) := x.enlargement.recover r

theorem raw_exact {r : (x.request z).Reply} (hr : (x.request z).Good r) :
    values (x.raw z r) = (x.saturated z).solutions ∩ (x.saturated x.old).solutions :=
  x.enlargement.internal_recover x.P.quotient x.relations x.kernel_eq x.quotient_class
    _ _ (x.full z) (x.full x.old) _ hr

theorem raw_length {r : (x.request z).Reply} (hr : (x.request z).Good r)
    {v : GeneratorCoset x.P.hull} (hv : x.raw z r = some v) : v.generators.length ≤ (s+n)^2 :=
  x.enlargement.internal_short x.P.quotient x.relations x.kernel_eq x.quotient_class
    _ _ (x.full z) (x.full x.old) _ hr _ hv

end GI.Faithful.Linked.Presented
