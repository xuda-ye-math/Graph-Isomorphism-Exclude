module

public import GIReduce.Graph.Rooted.Pair.Label

@[expose] public section

/-!
# A single generator for the initial stage

The two roots belong to disjoint components, so neither is adjacent
to the other. A swap preserves the stage precisely when the two
degree colors agree. In the other case the identity alone suffices.
-/

namespace GI.Graph.Rooted.Pair.Seed

variable {n : ℕ} (G H : SimpleGraph (Fin n)) (a b : Fin n)

abbrev Points := explored (U G H a b) (R G H a b) 0
abbrev GroupAt := stageGroup (U G H a b) (R G H a b) 0

def left : Points G H a b := ⟨.inl ⟨a,rfl⟩,.inl rfl⟩
def right : Points G H a b := ⟨.inr ⟨b,rfl⟩,.inr rfl⟩

theorem different : left G H a b ≠ right G H a b := by
  intro he
  have h := congrArg Subtype.val he
  contradiction

theorem cases_point (x : Points G H a b) : x = left G H a b ∨ x = right G H a b :=
  Or.imp Subtype.ext Subtype.ext x.property

theorem count : Nat.card (Points G H a b) = 2 := by
  rw [Points, Nat.card_coe_set_eq, explored_zero, R, roots_ncard]

private theorem no_edge (x y : Points G H a b) :
    ¬ (U G H a b).Adj x.val y.val := by
  rcases cases_point G H a b x with rfl | rfl <;>
    rcases cases_point G H a b y with rfl | rfl
  · exact (U G H a b).loopless.irrefl _
  · exact SimpleGraph.not_adj_sum_inl_inr _ _
  · exact fun h => SimpleGraph.not_adj_sum_inl_inr _ _ h.symm
  · exact (U G H a b).loopless.irrefl _

abbrev Same := color (U G H a b) (left G H a b).val = color (U G H a b) (right G H a b).val

theorem swap_mem (he : Same G H a b) :
    Equiv.swap (left G H a b) (right G H a b) ∈ GroupAt G H a b := by
  refine ⟨fun x => iff_of_true (Subtype.property _) x.property, ?_,
    fun _ _ => iff_of_false (no_edge G H a b _ _) (no_edge G H a b _ _)⟩
  intro x
  rcases cases_point G H a b x with rfl | rfl
  · rw [Equiv.swap_apply_left]
    exact he.symm
  · rw [Equiv.swap_apply_right]
    exact he

noncomputable def generator : GroupAt G H a b :=
  if h : color (U G H a b) (left G H a b).val = color (U G H a b) (right G H a b).val
    then ⟨Equiv.swap (left G H a b) (right G H a b), swap_mem G H a b h⟩
    else 1

private theorem determined (g h : GroupAt G H a b)
    (he : g.val (left G H a b) = h.val (left G H a b)) : g = h := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rcases cases_point G H a b x with rfl | rfl
  · exact he
  obtain ⟨z, hz⟩ := h.val.surjective (g.val (right G H a b))
  rcases cases_point G H a b z with rfl | rfl
  · exact (different G H a b (g.val.injective (he.trans hz))).elim
  · exact hz.symm

theorem alternatives (g : GroupAt G H a b) : g = 1 ∨ g = generator G H a b := by
  rcases cases_point G H a b (g.val (left G H a b)) with he | he
  · exact .inl (determined G H a b _ _ he)
  have hd := g.property.degree (left G H a b)
  rw [he] at hd
  right
  apply determined
  rw [he, generator, dite_eq_left hd.symm]
  exact (Equiv.swap_apply_left _ _).symm

noncomputable def generators : Generators (GroupAt G H a b) where
  elems := [generator G H a b]
  spans := by
    apply top_unique
    intro g _
    rcases alternatives G H a b g with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (List.mem_cons_self ..)

end GI.Graph.Rooted.Pair.Seed
