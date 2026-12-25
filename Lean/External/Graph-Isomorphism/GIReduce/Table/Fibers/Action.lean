module

public import GIReduce.Table.Payload

@[expose] public section

/-!
# An elementary string solver on small orbits

Take orbits of the original group once. A color class in a single orbit
is represented by its Boolean characteristic function on that orbit.
The corresponding individual set stabilizers intersect to the full color
stabilizer. Empty and singleton domains require no special assumption.
-/

namespace GI.Tables.Fibers

open GI.Faithful

variable {G : Type} [Group G] {d s n : ℕ} (R : Numbered d s G)
    (ρ : RightAction G (Fin n)) (c : Fin n → ℕ) (i : Fin n)

def points : Finset (Fin n) := Sift.reached ρ i R.gens (Fintype.card (Fin n))

abbrev Orbit := ↥(points R ρ i)

theorem in_orbit {j : Fin n} : j ∈ points R ρ i ↔ ∃ g, ρ.act i g = j := by
  rw [points, Sift.mem_reached]
  refine ⟨fun ⟨g, _, h⟩ => ⟨g, h⟩, ?_⟩
  rintro ⟨g, rfl⟩
  apply Sift.orbitReps_complete
  rw [R.generated]
  exact Subgroup.mem_top _

def center : Orbit R ρ i := ⟨i, (in_orbit R ρ i).mpr ⟨1, ρ.act_one _⟩⟩

def restricted : RightAction G (Orbit R ρ i) where
  act j g := ⟨ρ.act j.val g, by
    obtain ⟨u, hu⟩ := (in_orbit R ρ i).mp j.property
    exact (in_orbit R ρ i).mpr ⟨u * g, by rw [ρ.act_mul, hu]⟩⟩
  act_one _ := Subtype.ext (ρ.act_one _)
  act_mul _ _ _ := Subtype.ext (ρ.act_mul _ _ _)

abbrev Labels := Orbit R ρ i → Bool

def action : RightAction G (Labels R ρ i) where
  act a g j := a ((restricted R ρ i).act j g⁻¹)
  act_one a := by funext j; simp
  act_mul a g h := by funext j; simp [RightAction.act_mul]

def fiber : Labels R ρ i := fun j => decide (c i = c j.val)

def fixes (g : G) : Prop :=
  ∀ j : Orbit R ρ i, c i = c j.val ↔ c i = c (ρ.act j.val g)

theorem fixes_iff (g : G) :
    fixes R ρ c i g ↔ g ∈ (action R ρ i).stabilizer (fiber R ρ c i) := by
  rw [RightAction.mem_stabilizer]
  constructor
  · intro h
    funext j
    apply decide_eq_decide.mpr
    have he := h ((restricted R ρ i).act j g⁻¹)
    change (c i = c (ρ.act j.val g⁻¹) ↔ c i = c (ρ.act (ρ.act j.val g⁻¹) g)) at he
    rw [ρ.inv_act] at he
    exact he
  · intro h j
    have he := congrFun h ((restricted R ρ i).act j g)
    change decide (c i = c (ρ.act (ρ.act j.val g) g⁻¹)) = decide (c i = c (ρ.act j.val g)) at he
    rw [ρ.act_inv, decide_eq_decide] at he
    exact he

theorem all_iff (g : G) :
    (∀ j, fixes R ρ c j g) ↔ g ∈ ρ.colorStabilizer c := by
  constructor
  · intro h j
    exact (h j (center R ρ j)).mp rfl
  · intro h j k
    exact Iff.of_eq (congrArg (c j = ·) (h k.val))

def Constant : Prop := ∀ j : Orbit R ρ i, c i = c j.val

def Unique : Prop := ∀ j : Orbit R ρ i, c i = c j.val → i = j.val

instance : Decidable (Constant R ρ c i) := inferInstanceAs (Decidable (∀ j : Orbit R ρ i, c i = c j.val))

instance : Decidable (Unique R ρ c i) :=
  inferInstanceAs (Decidable (∀ j : Orbit R ρ i, c i = c j.val → i = j.val))

theorem constant_fixes (h : Constant R ρ c i) (g : G) : fixes R ρ c i g :=
  fun j => iff_of_true (h j) (h ((restricted R ρ i).act j g))

theorem unique_iff (h : Unique R ρ c i) (g : G) :
    fixes R ρ c i g ↔ g ∈ ρ.stabilizer i := by
  constructor
  · intro hf
    exact (h ((restricted R ρ i).act (center R ρ i) g) ((hf (center R ρ i)).mp rfl)).symm
  · intro hg j
    have hfix : ρ.act i g = i := hg
    constructor
    · intro hc
      rw [← h j hc, hfix]
    · intro hc
      have he : i = ρ.act j.val g := h ((restricted R ρ i).act j g) hc
      have hj := (ρ.actEquiv g).injective (hfix.trans he)
      exact congrArg c hj

theorem points_le : (points R ρ i).card ≤ n := by
  simpa only [Fintype.card_fin] using (Finset.card_le_univ (points R ρ i))

theorem labels_card : Fintype.card (Labels R ρ i) = 2 ^ (points R ρ i).card := by
  unfold Labels Orbit
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

end GI.Tables.Fibers
