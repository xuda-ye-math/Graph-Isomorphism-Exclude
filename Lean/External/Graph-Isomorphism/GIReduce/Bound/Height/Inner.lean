module

public import GIReduce.Bound.Height.Conjugate
public import GITheory.Group.Semisimple.Outer

@[expose] public section

/-!
# Inner automorphism tests on a faithful orbit
-/

namespace GI.Height.Compute

open Service Subgroup Function

variable {G T X : Type} [Group G] [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    (p q : G →* T) (s : List G) (D : Domain T X)

theorem Conjugates.unique (hp : Surjective p) {a b : T}
    (ha : Conjugates p q a) (hb : Conjugates p q b) : a = b := by
  apply Simple.conj_injective
  ext t
  obtain ⟨g,rfl⟩ := hp t
  exact (ha g).symm.trans (hb g)

variable [Fintype X] [DecidableEq X] [DecidableEq T]

def inner :=
  ((Orbit.candidates p q s D).map Inv.inv).find? fun t =>
    s.all fun g => decide (q g = t * p g * t⁻¹)

theorem inner_iff (hs : listGroup s = ⊤) (hp : Surjective p) (t : T) :
    inner p q s D = some t ↔ Conjugates p q t := by
  have h : ∀ u, (s.all fun g => decide (q g = u * p g * u⁻¹)) = true ↔
      Conjugates p q u := by
    intro u
    simp only [List.all_eq_true,decide_eq_true_eq,conjugates_iff p q s hs u]
  unfold inner
  constructor
  · intro he
    have he' := List.find?_some he
    exact (h _).mp he'
  intro ht
  have hm : t ∈ (Orbit.candidates p q s D).map Inv.inv :=
    List.mem_map.mpr ⟨t⁻¹,Orbit.complete p q s D hs hp ht,inv_inv t⟩
  cases he : List.find? _ _ with
  | none => exact (List.find?_eq_none.mp he _ hm ((h _).mpr ht)).elim
  | some u =>
    have he' := List.find?_some he
    exact congrArg some (Conjugates.unique p q hp ((h _).mp he') ht)

theorem inner_some (hs : listGroup s = ⊤) (hp : Surjective p) :
    (inner p q s D).isSome ↔ ∃ t, Conjugates p q t := by
  rw [Option.isSome_iff_exists]
  exact exists_congr (inner_iff p q s D hs hp)

end GI.Height.Compute

