module

public import GIReduce.Table.One.Matching
public import GIReduce.Query.Bounds

@[expose] public section

/-!
# T2. Writing the generators after alignment

Enumerate one single-coordinate copy of each matched list and at most
one lifted swap for every ordered pair of rows. Thus both the independent
coset and its list length are determined by the input matrix.
-/

namespace GI.Tables.Grid.Assignment

variable {G : Type} [Group G] {t : Grid G} (a : t.Assignment)

abbrev GroupOf (t : Grid G) := Wreath G (Fin t.rows)

def lifts (i j : Fin t.rows) : List (GroupOf t) :=
  (t.cell i (a.σ j)).toList.map fun z => exchange i j (z.rep * (a.matched j).rep⁻¹)

def generators : List (GroupOf t) :=
  (List.finRange t.rows).flatMap fun i =>
    (a.matched i).generators.map (Wreath.singleMap G _ i) ++
      (List.finRange t.rows).flatMap (a.lifts i)

theorem generators_length (b : ℕ) (hb : ∀ i, (a.matched i).generators.length ≤ b) :
    a.generators.length ≤ t.rows * (b + t.rows) := by
  apply le_trans (Query.flatMap_length_le _ _ (b + t.rows) ?_) (by rw [List.length_finRange])
  intro i _
  rw [List.length_append, List.length_map]
  apply Nat.add_le_add (hb i)
  apply le_trans (Query.flatMap_length_le _ _ 1 ?_) (by rw [List.length_finRange, Nat.mul_one])
  intro j _
  rw [lifts, List.length_map]
  cases t.cell i (a.σ j) <;> simp

variable (hc : Rectangle (entries t.cell))

theorem lifts_mem (i j : Fin t.rows) (w : GroupOf t) (hw : w ∈ a.lifts i j) :
    w ∈ (a.frame hc).independent := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
  rw [Option.mem_toList] at hz
  apply (a.frame hc).exchange_mem
  change _ * (a.matched j).rep ∈ entries t.cell i (a.σ j)
  rw [inv_mul_cancel_right, entries, hz]
  exact mem_rightSet_self _ _

theorem generators_le : listGroup a.generators ≤ (a.frame hc).independent := by
  apply (Subgroup.closure_le _).mpr
  intro w hw
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp (show w ∈ a.generators from hw)
  rcases List.mem_append.mp hi with hm | hm
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact (a.frame hc).single_mem ((a.link_self hc _ _).mpr (Subgroup.subset_closure hx))
  · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hm
    exact a.lifts_mem hc _ _ _ hj

theorem le_generators : (a.frame hc).independent ≤ listGroup a.generators := by
  apply (a.frame hc).independent_le
  · intro i x hx
    have hsub : listGroup (a.matched i).generators ≤
        (listGroup a.generators).comap (Wreath.singleMap G _ i) := by
      apply (Subgroup.closure_le _).mpr
      intro z hz
      exact Subgroup.subset_closure (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨z, hz, rfl⟩))⟩)
    exact hsub ((a.link_self hc i x).mp hx)
  · rintro i j ⟨x, hx⟩
    have h := (t.edge_iff i (a.σ j)).mpr ⟨_, hx⟩
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
    have hw : exchange i j (z.rep * (a.matched j).rep⁻¹) ∈ a.lifts i j :=
      List.mem_map.mpr ⟨z, Option.mem_toList.mpr hz, rfl⟩
    refine ⟨_, a.lifts_mem hc _ _ _ hw, Subgroup.subset_closure ?_, rfl⟩
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hw⟩))⟩

theorem generators_exact : listGroup a.generators = (a.frame hc).independent :=
  le_antisymm (a.generators_le hc) (a.le_generators hc)

def coset : GeneratorCoset (GroupOf t) :=
  ⟨a.generators, ⟨fun i => (a.matched i).rep, a.σ⁻¹⟩⟩

include hc in
theorem coset_iff (w : GroupOf t) :
    w ∈ a.coset.solutions ↔ ∀ i, w.base i ∈ entries t.cell i (w.outer⁻¹ i) := by
  rw [GeneratorCoset.solutions, coset, a.generators_exact hc]
  exact (a.frame hc).rightSet_iff w

end GI.Tables.Grid.Assignment

namespace GI.Tables.Input.Assignment

variable {G : Type} [Group G] {t : Input G} (a : t.Assignment)

theorem diagonal_iff (x : G) : diagonal t.action x ∈ a.coset.solutions ↔ x ∈ t.solutions := by
  rw [a.coset_iff t.compatible.ternary]
  simp only [diagonal, MonoidHom.coe_mk, OneHom.coe_mk, RightAction.inv_toPerm_apply]
  rfl

end GI.Tables.Input.Assignment
