module

public import GITheory.Group.Composition
public import GITheory.Group.Sift
public import GITheory.Table.Branches
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# I4. Internal intersections on explicit permutation covers

Lists and representatives are lifts. Both input subgroups contain the
denominator. A valid reply gives the entire lifted intersection, with one
representative and a compressed generating list, or proves emptiness.
-/

namespace GI.Faithful

/-- An arbitrary quotient instance. The degree bound applies to the
simple sections of the quotient, even when the cover falls outside it. -/
structure Internal (d : ℕ) where
  degree : ℕ
  cover : Cover (Fin degree)
  classBound : GammaHat d cover.denote
  left : GeneratorCoset cover.group
  right : GeneratorCoset cover.group
  left_full : cover.denominator ≤ listGroup left.generators
  right_full : cover.denominator ≤ listGroup right.generators

namespace Internal

variable {d : ℕ} (q : Internal d)

abbrev Reply := Option (GeneratorCoset q.cover.group)

def target : Set q.cover.group := q.left.solutions ∩ q.right.solutions

def quotientTarget : Set q.cover.denote :=
  (q.left.project q.cover.project).solutions ∩ (q.right.project q.cover.project).solutions

/-- Absolute quadratic generator compression applies to explicit permutation
lists, independently of the size of the quotient. -/
def Compact : Prop :=
  q.cover.generators.length ≤ q.degree ^ 2 ∧ q.cover.relations.length ≤ q.degree ^ 2 ∧
    q.left.generators.length ≤ q.degree ^ 2 ∧ q.right.generators.length ≤ q.degree ^ 2

def Good (r : q.Reply) : Prop :=
  (GeneratorCoset.interpret r).solutions = q.target ∧
    ∀ a, r = some a → a.generators.length ≤ q.degree ^ 2

theorem left_spec : LiftSpec q.cover (listGroup q.left.generators)
    ((listGroup q.left.generators).map q.cover.project) := ⟨q.left_full, rfl⟩

theorem right_spec : LiftSpec q.cover (listGroup q.right.generators)
    ((listGroup q.right.generators).map q.cover.project) := ⟨q.right_full, rfl⟩

theorem target_lifts : q.target = q.cover.project ⁻¹' q.quotientTarget := by
  unfold target quotientTarget GeneratorCoset.solutions GeneratorCoset.project
  rw [listGroup_map, listGroup_map, q.left_spec.coset, q.right_spec.coset]
  rfl

theorem project_target : q.cover.project '' q.target = q.quotientTarget := by
  rw [q.target_lifts, Set.image_preimage_eq _ q.cover.project_surjective]

theorem project_reply (r : q.Reply) (h : q.Good r) :
    (GeneratorCoset.interpret (r.map (GeneratorCoset.project q.cover.project))).solutions =
      q.quotientTarget := by
  rw [← q.project_target, ← h.1]
  cases r with
  | none => exact (Set.image_empty _).symm
  | some a => exact GeneratorCoset.project_correct _ a

theorem none_iff (r : q.Reply) (h : q.Good r) :
    r = none ↔ ¬ ∃ x, x ∈ q.quotientTarget := by
  have he := q.project_reply r h
  rw [← he]
  cases r with
  | none => simp [GeneratorCoset.interpret, CosetAnswer.solutions]
  | some a =>
    exact iff_of_false (by simp)
      (fun hn => hn ⟨q.cover.project a.rep, mem_rightSet_self _ _⟩)

theorem full_subgroup (a : GeneratorCoset q.cover.group) (h : q.Good (some a)) :
    listGroup a.generators = listGroup q.left.generators ⊓ listGroup q.right.generators ∧
      a.rep ∈ q.target := by
  have he : RightSet (listGroup a.generators) a.rep = q.target := h.1
  have hw : a.rep ∈ q.target := he ▸ mem_rightSet_self _ _
  have hi := rightSet_inter _ _ _ _ _ (show a.rep ∈ q.left.solutions ∩ q.right.solutions from hw)
  exact ⟨((rightSet_eq_iff _ _ _ _).mp (he.trans hi)).1, hw⟩

theorem denominator_retained (a : GeneratorCoset q.cover.group) (h : q.Good (some a)) :
    q.cover.denominator ≤ listGroup a.generators := by
  rw [(q.full_subgroup a h).1]
  exact le_inf q.left_full q.right_full

/-- Rounding up the logarithm retains the elementary degree-square estimate. -/
noncomputable def logOrder : ℕ := Nat.clog 2 (Nat.card q.cover.denote)

theorem logOrder_le : q.logOrder ≤ q.degree ^ 2 := by
  apply Nat.clog_le_of_le_pow
  calc
    Nat.card q.cover.denote ≤ Nat.card q.cover.group :=
      Nat.card_le_card_of_surjective q.cover.project q.cover.project_surjective
    _ ≤ Nat.card (Equiv.Perm (Fin q.degree)) := Subgroup.card_le_card_group _
    _ = q.degree.factorial := by rw [Nat.card_perm, Nat.card_fin]
    _ ≤ q.degree ^ q.degree := Nat.factorial_le_pow _
    _ ≤ (2 ^ q.degree) ^ q.degree := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (q.degree ^ 2) := by rw [← Nat.pow_mul, Nat.pow_two]

/-- Compressing a returned list preserves all representatives and solutions. -/
noncomputable def compress (r : q.Reply) : q.Reply :=
  r.map fun a => ⟨compressGenerators a.generators, a.rep⟩

theorem compress_good (r : q.Reply) (h : (GeneratorCoset.interpret r).solutions = q.target) :
    q.Good (q.compress r) := by
  cases r with
  | none => exact ⟨h, fun _ he => by contradiction⟩
  | some a =>
    refine ⟨?_, ?_⟩
    · change RightSet (listGroup (compressGenerators a.generators)) a.rep = q.target
      rw [listGroup_compressGenerators]
      exact h
    · intro b hb
      cases Option.some.inj hb
      simpa [Nat.pow_two] using
        compressGenerators_length q.cover.group.subtype q.cover.group.subtype_injective a.generators

end Internal

/-- Recursive inputs have no denominator and have been compressed by the parent. -/
structure Input (d : ℕ) extends Internal d where
  faithful : cover.denominator = ⊥
  compact : toInternal.Compact

namespace Input

variable {d : ℕ} (q : Input d)

theorem projection_injective : Function.Injective q.cover.project := by
  rw [← MonoidHom.ker_eq_bot_iff, q.cover.ker_project, q.faithful]

theorem group_class : GammaHat d q.cover.group :=
  GammaHat.of_injective q.cover.project q.projection_injective q.classBound

/-- The trivial branch uses no group algorithm. -/
def trivialReply : q.toInternal.Reply := some ⟨[], 1⟩

theorem trivial_good (h : q.degree ≤ 1) : q.toInternal.Good q.trivialReply := by
  have : Subsingleton (Fin q.degree) := ⟨fun x y => Fin.ext (by omega)⟩
  have : Subsingleton q.cover.group := inferInstance
  constructor
  · ext x
    have ha : x = q.left.rep := Subsingleton.elim _ _
    have hb : x = q.right.rep := Subsingleton.elim _ _
    have he : x = 1 := Subsingleton.elim _ _
    exact iff_of_true (he.symm ▸ mem_rightSet_self _ _)
      ⟨ha.symm ▸ mem_rightSet_self _ _, hb.symm ▸ mem_rightSet_self _ _⟩
  · intro a ha
    cases Option.some.inj ha
    exact Nat.zero_le _

end Input

end GI.Faithful
