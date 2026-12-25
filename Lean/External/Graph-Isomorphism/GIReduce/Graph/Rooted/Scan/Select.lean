module

public import GIReduce.Graph.Rooted.Scan.Data
public import GIReduce.Graph.RootSearch

@[expose] public section

/-!
# Correctness of the generator mask

An empty mask forces the entire generated group to fix the distinguished
point. A nonempty mask selects an actual generator from the supplied list.
The argument allows any ordering and repeated or redundant generators.
-/

namespace GI.Graph.Rooted

theorem Domain.first_marked (d : Domain) (h : d.size ≠ 0) :
    d.select 0 < d.bound ∧ d.mask (d.select 0) = 1 := by
  let X := {i : ℕ // i < d.bound ∧ d.mask i = 1}
  have showX : d.Shows (fun i : X => i.val) := by
    refine ⟨Subtype.val_injective, fun i => i.property.1, fun i hi => ?_⟩
    exact ⟨fun hi' => ⟨⟨i, hi, hi'⟩, rfl⟩, by rintro ⟨j, rfl⟩; exact j.property.2⟩
  have pos : 0 < Nat.card X := by rw [← showX.size_eq]; omega
  rw [showX.select_eq ⟨0, pos⟩]
  exact (showX.index.symm ⟨0, pos⟩).property

theorem Domain.not_marked (d : Domain) (h : d.size = 0) (i : ℕ) (hi : i < d.bound) :
    d.mask i ≠ 1 := by
  intro bit
  have e : d.rank i < d.size := Domain.rank_lt bit hi
  omega

namespace Pair

variable {X : Type} {K : Subgroup (Equiv.Perm X)} {s : Generators K} {t : Table}
    {e : X ≃ Fin (Nat.card X)} (ht : t.Tracks s.elems e K.subtype)

include ht

theorem movers_empty (a : X) (h : (movers t (e a).val).size = 0) (g : K) :
    g.val a = a := by
  classical
  apply firstMoving_none s a _ g
  simp only [firstMoving, List.find?_eq_none, decide_eq_true_eq, not_not]
  intro f hf
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hf
  have hi : i.val < t.count := ht.length.symm ▸ i.isLt
  have fix := Domain.not_marked _ h i.val hi
  change (if t.image i.val (e a).val = (e a).val then 0 else 1) ≠ 1 at fix
  rw [ht.move] at fix
  exact e.injective (Fin.ext (by by_contra ne; exact fix (ite_eq_right ne)))

theorem movers_select (a : X) (h : (movers t (e a).val).size ≠ 0) :
    ∃ g : K, g.val a ≠ a ∧ ∀ y,
      t.image ((movers t (e a).val).select 0) (e y).val = (e (g.val y)).val := by
  obtain ⟨lt, bit⟩ := Domain.first_marked _ h
  let i : Fin s.elems.length := ⟨_, lt.trans_eq ht.length⟩
  refine ⟨s.elems.get i, ?_, ht.move i⟩
  change (if t.image i.val (e a).val = (e a).val then 0 else 1) = 1 at bit
  intro he
  rw [ht.move, show K.subtype (s.elems.get i) a = a from he, ite_eq_left rfl] at bit
  contradiction

end Pair

end GI.Graph.Rooted
