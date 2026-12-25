module

public import GIReduce.Bound.LogSquared.Wide.Generated

@[expose] public section

/-!
# Restriction of the first pass without increasing the class parameter

The ambient permutation action can have any class. Only the image of
the generated subgroup after dividing out the kernel matters here.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G H : Type} [Group G] [Group H] {d D s q : ℕ}

variable (a b : GeneratorCoset G) (μ : G →* H) (rels : List G) (hr : listGroup rels = μ.ker)
    (ha : μ.ker ≤ listGroup a.generators) (hb : μ.ker ≤ listGroup b.generators)
    (R : Numbered D s G) (hc : GammaHat d (μ.comp (joint a b).subtype).range)

def denominator := Service.liftList (joint a b) rels (hr.le.trans (kernel_inside a b μ ha))

theorem generates : listGroup (denominator a b μ rels hr ha) = (visible a b μ).ker := by
  rw [denominator,Service.liftList_eq,hr,visible_ker]

def internal : Internal d :=
  (numbered a b R).internal (visible a b μ) _ (generates a b μ rels hr ha) hc
    (left a b) (right a b) (visible_full a b μ ha hb).1 (visible_full a b μ ha hb).2

theorem compact : (internal a b μ rels hr ha hb R hc).Compact :=
  (numbered a b R).internal_compact _ _ _ _ _ _ _ _

theorem length : (internal a b μ rels hr ha hb R hc).measure ≤ (s+2)^5 :=
  (numbered a b R).internal_length _ _ _ _ _ _ _ _

theorem order [Finite H] :
    Nat.card (internal a b μ rels hr ha hb R hc).cover.denote ≤ Nat.card H :=
  ((numbered a b R).internal_card _ _ _ _ _ _ _ _).trans (Subgroup.card_le_card_group _)

variable (z : (internal a b μ rels hr ha hb R hc).Reply)
    (hz : (internal a b μ rels hr ha hb R hc).Good z)

def extract := extend (joint a b) ((numbered a b R).recover z)

include hz in
theorem extraction :
    (GeneratorCoset.interpret (extract a b μ rels hr ha hb R hc z)).solutions =
      a.solutions ∩ b.solutions ∧
    ∀ v, extract a b μ rels hr ha hb R hc z = some v → v.generators.length ≤ s^2 := by
  refine ⟨recover a b _ ((numbered a b R).internal_recover _ _ _ _ _ _ _ _ z hz),?_⟩
  intro v hv
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hv
  rw [GeneratorCoset.project,List.length_map]
  exact (numbered a b R).internal_short _ _ _ _ _ _ _ _ z hz u hu

end GI.LogSquared.Wide
