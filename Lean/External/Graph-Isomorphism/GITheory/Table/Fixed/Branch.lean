module

public import GITheory.Table.Fixed.OrbitLayer
public import GITheory.Table.Fixed.Conjugation

@[expose] public section

/-!
# Replacing an aligned parent pair by conjugation tables

Try each possible image of one child. After alignment the matching
element must fix that child. The section labels then move by conjugation.
Repeated labels of the same child impose the same original condition.
Each resulting table has the rectangle law, and all translated answers
together give exactly the required parent entry.
-/

namespace GI.Tables.Fixed.OrbitLayer

variable {G : Type} [Group G] {n : ℕ} {B U : Subgroup G} [B.Normal]
    {ρ : RightAction G (Fin n)} (p : OrbitLayer ρ U) (L : Transversal B U)
    (a : Fin p.count) (T : Table G (Fin n)) (u : G)

def row (i : L.Index) : Fin n := ρ.act (p.child a) (L.atIndex i)

theorem row_parent (i : L.Index) : p.layer.parent (p.row L a i) = a :=
  (p.child_iff _ _).mpr ⟨_, L.mem i, rfl⟩

def target (i : L.Index) := L.atIndex i * u

theorem target_parent (i : L.Index) : p.action.act a (target L u i) = p.action.act a u := by
  rw [target, p.action.act_mul, (p.action.ker_iff_fixed _).mp (p.kernel (L.mem i))]

theorem rows_cover (hb : B ≤ ρ.toPerm.ker) {x : Fin n} (hx : p.layer.parent x = a) :
    ∃ i : L.Index, p.row L a i = x := by
  obtain ⟨g, hg, rfl⟩ := (p.child_iff _ _).mp hx
  obtain ⟨z, hz, he⟩ := L.covers g hg
  obtain ⟨i, rfl⟩ := List.get_of_mem hz
  exact ⟨i, Transversal.act_eq_of_code ρ hb _ he⟩

variable [U.Normal] [DecidablePred (· ∈ B)]

def branch : Table G L.Index := fun i j =>
  {g | ρ.act (p.child a) g = p.child a ∧ L.action.act i g = j ∧
    g * u ∈ T (p.row L a i) (ρ.act (p.row L a j) u)}

theorem branch_compatible (ht : Rectangle T) : Compatible L.action (p.branch L a T u) where
  moves _ _ _ hg := hg.2.1
  ternary := by
    intro i i' j j' g h k hg hh hk
    refine ⟨ρ.act_ternary hg.1 hh.1 hk.1, L.action.act_ternary hg.2.1 hh.2.1 hk.2.1, ?_⟩
    have he := ht hg.2.2 hh.2.2 hk.2.2
    rw [mul_inv_rev, ← mul_assoc (g * u) u⁻¹, mul_inv_cancel_right, ← mul_assoc] at he
    exact he

variable (hb : B ≤ ρ.toPerm.ker)

include hb in
theorem row_move (g : G) (hg : ρ.act (p.child a) g = p.child a) (i : L.Index) :
    p.row L a (L.action.act i g) = ρ.act (p.row L a i) g :=
  L.equivariant ρ hb _ _ hg _

include hb in
theorem branch_iff (g : G) :
    g ∈ Matches L.action (p.branch L a T u) ↔
      ρ.act (p.child a) g = p.child a ∧
        g * u ∈ p.layer.table T a (p.action.act a u) := by
  rw [p.layer.table_iff]
  constructor
  · intro hg
    have hfix := (hg ⟨0, L.positive⟩).1
    have hp := p.layer.respects (p.child a) g
    rw [hfix, p.child_parent] at hp
    refine ⟨hfix, by rw [p.action.act_mul, ← hp], ?_⟩
    intro x hx
    obtain ⟨i, rfl⟩ := p.rows_cover L a hb hx
    rw [ρ.act_mul, ← p.row_move L a hb g hfix]
    exact (hg i).2.2
  · rintro ⟨hfix, _, h⟩ i
    refine ⟨hfix, rfl, ?_⟩
    rw [p.row_move L a hb g hfix, ← ρ.act_mul]
    exact h _ (p.row_parent L a i)

def translated (i : L.Index) : Set G :=
  (fun g => g * target L u i) '' Matches L.action (p.branch L a T (target L u i))

include hb in
theorem all_branches :
    (⋃ i, p.translated L a T u i) = p.layer.table T a (p.action.act a u) := by
  ext g
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i, z, hz, rfl⟩
    have he := ((p.branch_iff L a T _ hb z).mp hz).2
    rwa [p.target_parent] at he
  intro hg
  have hp := ((p.layer.table_iff _ _ _ _).mp hg).1
  have he : p.layer.parent (ρ.act (p.child a) (g * u⁻¹)) = a := by
    rw [p.layer.respects, p.child_parent, p.action.act_mul, hp, p.action.act_inv]
  obtain ⟨i, hi⟩ := p.rows_cover L a hb he
  have hfix : ρ.act (p.child a) (g * (target L u i)⁻¹) = p.child a := by
    rw [target, mul_inv_rev, ← mul_assoc, ρ.act_mul, ← hi]
    exact ρ.act_inv _ _
  refine ⟨i, g * (target L u i)⁻¹, ?_, inv_mul_cancel_right _ _⟩
  rw [p.branch_iff L a T _ hb, inv_mul_cancel_right, p.target_parent]
  exact ⟨hfix, hg⟩

include hb in
theorem branches_closed (ht : Compatible ρ T) : TernaryClosed (⋃ i, p.translated L a T u i) := by
  rw [p.all_branches L a T u hb]
  exact (p.layer.compatible ht).ternary.entry _ _

end GI.Tables.Fixed.OrbitLayer
