module

public import GIReduce.Abelian.Preliminary.Cover.Pull

@[expose] public section

/-!
# All pairs agreeing in a chart quotient

A filtered right coset can be paired against the original first side
without computing a quotient image. The bounds on the actual generator
lists also hold for arbitrary, possibly incorrect, service replies.
-/

namespace GI.Abelian.Preliminary.Cover

open GI.Faithful GI.FiniteAlgebra.Transport

variable {H : Type} [Group H] {P : Type*} [Group P] (f : H →* P)
    (N : List H) (S T : GeneratorCoset H)
    {n : ℕ} (u : H →* Perm n) (hu : Function.Injective u)

def pairs (a : Option (GeneratorCoset H)) :=
  align N S u hu (filter N T u hu a)

theorem full_pairs (hN : listGroup N = f.ker) (a : Option (GeneratorCoset H))
    (ha : answers a = T.solutions ∩ f ⁻¹' (f '' S.solutions)) :
    answers (align N S u hu a) = pairedSet f S.solutions T.solutions := by
  rw [align_exact f N S u hu hN a (ha ▸ Set.inter_subset_right),ha]
  ext p
  exact ⟨fun hp => ⟨hp.1,hp.2.1.1,hp.2.2⟩,
    fun hp => ⟨hp.1,⟨hp.2.1,p.1,hp.1,hp.2.2⟩,hp.2.2⟩⟩

theorem pairs_exact (hN : listGroup N = f.ker) (a : Option (GeneratorCoset H))
    (ha : (question N S T).Correct a) :
    answers (pairs N S T u hu a) = pairedSet f S.solutions T.solutions :=
  full_pairs f N S T u hu hN _ (filter_exact f N S T u hu hN a ha)

def overhead (n : ℕ) (s N : List H) :=
  s.length + N.length + (n+(n+n))*((n+n)+n)

theorem align_length (a : Option (GeneratorCoset H)) (r : GeneratorCoset (H × H))
    (hr : align N S u hu a = some r) :
    ∃ t, a = some t ∧ r.generators.length ≤ t.generators.length + overhead n S.generators N := by
  obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hr
  refine ⟨t,ht,?_⟩
  rw [Lifts.pull,List.length_append,List.length_map]
  exact Nat.add_le_add_left (lift_size S.generators N u hu) _

theorem filter_length (a : Option (GeneratorCoset H)) (r : GeneratorCoset H)
    (hr : filter N T u hu a = some r) :
    ∃ t, a = some t ∧ r.generators.length ≤ t.generators.length + overhead n T.generators N := by
  obtain ⟨p,hp,he⟩ := exit_length r hr
  obtain ⟨t,ht,hb⟩ := align_length N T u hu a p hp
  exact ⟨t,ht,he.le.trans hb⟩

theorem pairs_length (a : Option (GeneratorCoset H)) (r : GeneratorCoset (H × H))
    (hr : pairs N S T u hu a = some r) :
    ∃ t, a = some t ∧ r.generators.length ≤ t.generators.length +
      overhead n T.generators N + overhead n S.generators N := by
  obtain ⟨b,hb,ha⟩ := align_length N S u hu _ r hr
  obtain ⟨t,ht,he⟩ := filter_length N T u hu a b hb
  exact ⟨t,ht,ha.trans (Nat.add_le_add_right he _)⟩

end GI.Abelian.Preliminary.Cover
