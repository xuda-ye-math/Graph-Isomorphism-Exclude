module

public import GITheory.Bound.Linked.Samples
public import GIReduce.Table.Entries
public import GITheory.Group.Sift.Rebuild

@[expose] public section

/-!
# Computing compatibility from raw entry answers

The verifier tests only elements listed by the sample construction.
It uses permutation sifting for membership and performs no group
enumeration. Failed checks can terminate an invalid service trace.
-/

namespace GI.Faithful.Linked

variable {Q : Type} [Group Q] {d s m : ℕ} (R : Numbered d s Q)
    (ρ : RightAction Q (Fin m)) (t : Fin m → Fin m → Answer Q)

def equality (x y : Q) : Decidable (x = y) :=
  decidable_of_iff (R.action x = R.action y) R.injective.eq_iff

def member (l : List Q) (g : Q) : Bool :=
  letI := equality R
  Sift.fastMember (RightAction.ofPerm R.action) (List.finRange s) l g

theorem member_spec : MembershipSpec (member R) := by
  let := equality R
  exact Sift.fastMember_correct _ (by rw [RightAction.toPerm_ofPerm]; exact R.injective)
    _ List.mem_finRange

def belongs (z : Answer Q) (g : Q) : Bool :=
  match z with
  | none => false
  | some u => member R u.generators (g * u.rep⁻¹)

theorem belongs_iff (z : Answer Q) (g : Q) : belongs R z g = true ↔ g ∈ values z := by
  cases z with
  | none => exact iff_of_false Bool.false_ne_true id
  | some u => exact member_spec R _ _

def moves := (List.finRange m).all fun i => (List.finRange m).all fun j =>
  (samples (t i j)).all fun g => decide (ρ.act i g = j)

def rectangles := (List.finRange m).all fun i => (List.finRange m).all fun i' =>
  (List.finRange m).all fun j => (List.finRange m).all fun j' =>
  (samples (t i j)).all fun g => (samples (t i' j)).all fun h =>
    (samples (t i' j')).all fun k => belongs R (t i j') (g*h⁻¹*k)

def validate := moves ρ t && rectangles R t

theorem moves_iff : moves ρ t = true ↔ ∀ i j g, g ∈ values (t i j) → ρ.act i g = j := by
  simp only [moves,List.all_eq_true,List.mem_finRange,forall_true_left,decide_eq_true_eq]
  constructor
  · intro h i j
    exact sample_cover (Z := {g | ρ.act i g = j})
      (fun _ _ _ hg hh hk => ρ.act_ternary hg hh hk) (t i j) (h i j)
  exact fun h i j g hg => h i j g (sample_mem hg)

theorem rectangles_iff : rectangles R t = true ↔ Rectangle (Tables.entries t) := by
  simp only [rectangles,List.all_eq_true,List.mem_finRange,forall_true_left,belongs_iff]
  constructor
  · intro h i i' j j' g u k hg hu hk
    have hc := (ternary_iff_cosetAnswer (values (t i j'))).mpr
      ⟨GeneratorCoset.interpret (t i j'),rfl⟩
    exact samples_rectangle hc _ _ _ (h i i' j j') hg hu hk
  exact fun h _ _ _ _ _ hg _ hu _ hk => h (sample_mem hg) (sample_mem hu) (sample_mem hk)

theorem validate_iff : validate R ρ t = true ↔ Compatible ρ (Tables.entries t) := by
  rw [validate,Bool.and_eq_true,moves_iff,rectangles_iff]
  exact ⟨fun h => ⟨fun _ _ _ => h.1 _ _ _,h.2⟩,
    fun h => ⟨fun _ _ _ hg => h.moves hg,h.ternary⟩⟩

def checked (h : validate R ρ t = true) : Tables.Input Q :=
  ⟨m,ρ,t,(validate_iff R ρ t).mp h⟩

end GI.Faithful.Linked
