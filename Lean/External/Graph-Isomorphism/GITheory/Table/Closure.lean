module

public import GIModel.Table
public import GITheory.Group.Coset

@[expose] public section

/-!
# Full coset answers to compatible tables

G1, lemma on solution cosets. The arguments also apply to empty row sets,
empty entries and nonfaithful actions.
-/

namespace GI

variable {G X C : Type*} [Group G] {ρ : RightAction G X} {T : Table G X}

theorem Rectangle.entry {I J : Type*} {U : I → J → Set G} (h : Rectangle U)
    (i : I) (j : J) : TernaryClosed (U i j) :=
  fun _ _ _ hg hh hk => h hg hh hk

theorem Compatible.entry (h : Compatible ρ T) (i j : X) :
    ∃ a : CosetAnswer G, a.solutions = T i j :=
  (ternary_iff_cosetAnswer _).mp (h.ternary.entry i j)

theorem RightAction.act_ternary (ρ : RightAction G X) {i i' j j' : X} {g h k : G}
    (hg : ρ.act i g = j) (hh : ρ.act i' h = j) (hk : ρ.act i' k = j') :
    ρ.act i (g * h⁻¹ * k) = j' := by
  rw [ρ.act_mul, ρ.act_mul, hg, ← hh, ρ.act_inv, hk]

/-- Follow each row forward by the first solution, back by the second
and forward by the third. -/
theorem matches_ternary (ht : Compatible ρ T) : TernaryClosed (Matches ρ T) := by
  intro g h k hg hh hk i
  let i' := ρ.act (ρ.act i g) h⁻¹
  have hmid : h ∈ T i' (ρ.act i g) := by
    simpa [i'] using hh i'
  rw [ρ.act_mul, ρ.act_mul]
  exact ht.ternary (hg i) hmid (hk i')

theorem matches_cosetAnswer (ht : Compatible ρ T) :
    ∃ a : CosetAnswer G, a.solutions = Matches ρ T :=
  (ternary_iff_cosetAnswer _).mp (matches_ternary ht)

theorem matches_of_isEmpty [IsEmpty X] (ρ : RightAction G X) (T : Table G X) :
    Matches ρ T = Set.univ :=
  Set.eq_univ_of_forall fun _ i => isEmptyElim i

theorem matches_of_empty_row {i : X} (h : ∀ j, T i j = ∅) :
    Matches ρ T = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro g hg
  have hi := hg i
  rw [h] at hi
  exact hi

theorem stringTable_compatible (ρ : RightAction G X) (a b : X → C) :
    Compatible ρ (stringTable ρ a b) where
  moves _ _ _ hg := hg.1
  ternary _ _ _ _ _ _ _ hg hh hk :=
    ⟨ρ.act_ternary hg.1 hh.1 hk.1, hg.2.trans (hh.2.symm.trans hk.2)⟩

theorem stringTable_iff (ρ : RightAction G X) (a b : X → C) (g : G) :
    g ∈ Matches ρ (stringTable ρ a b) ↔ ∀ i, a i = b (ρ.act i g) :=
  ⟨fun h i => (h i).2, fun h i => ⟨rfl, h i⟩⟩

/-- Equal strings recover the entire color stabilizer, including the action
kernel. -/
theorem stringTable_self (ρ : RightAction G X) (a : X → C) :
    Matches ρ (stringTable ρ a a) = (ρ.colorStabilizer a : Set G) := by
  ext g
  exact stringTable_iff ρ a a g

/-- The source subgroup of a successful string match is determined by the
source string, independently of the chosen witness. -/
theorem stringTable_rightSet (ρ : RightAction G X) (a b : X → C) (w : G)
    (hw : w ∈ Matches ρ (stringTable ρ a b)) :
    Matches ρ (stringTable ρ a b) = RightSet (ρ.colorStabilizer a) w := by
  have hw' := (stringTable_iff ρ a b w).mp hw
  ext g
  rw [stringTable_iff, mem_rightSet, RightAction.mem_colorStabilizer]
  apply forall_congr'
  intro i
  rw [hw' (ρ.act i (g * w⁻¹)), ← ρ.act_mul, inv_mul_cancel_right]

/-- A full coset answer supplies both the witness and *all* source symmetries
needed for the next filter. -/
theorem stringTable_answer (ρ : RightAction G X) (a b : X → C)
    (K : Subgroup G) (w : G)
    (h : RightSet K w = Matches ρ (stringTable ρ a b)) :
    K = ρ.colorStabilizer a ∧ ∀ i, a i = b (ρ.act i w) := by
  have hw : w ∈ Matches ρ (stringTable ρ a b) := h ▸ mem_rightSet_self K w
  have heq := h.trans (stringTable_rightSet ρ a b w hw)
  exact ⟨((rightSet_eq_iff _ _ _ _).mp heq).1, (stringTable_iff ρ a b w).mp hw⟩

end GI
