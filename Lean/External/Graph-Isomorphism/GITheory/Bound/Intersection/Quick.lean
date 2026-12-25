module

public import GITheory.Bound.Intersection.EnumerationCost

@[expose] public section

/-!
# Elementary tests for the direct solver

A list inclusion and a visible representative difference can certify
containment of one coset in another. Two singleton cosets suffice to
certify some negative answers. All tests are on the explicit lifts.
-/

namespace GI.Faithful

namespace Quick

variable {G : Type*} [Group G] [DecidableEq G]

def visible (b : GeneratorCoset G) (x : G) : Bool :=
  decide (x = 1) || decide (x ∈ b.generators)

theorem visible_mem (b : GeneratorCoset G) {x : G} (h : visible b x) :
    x ∈ listGroup b.generators := by
  simp only [visible, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | hm
  · exact Subgroup.one_mem _
  · exact Subgroup.subset_closure hm

def contained (a b : GeneratorCoset G) : Bool :=
  visible b (a.rep * b.rep⁻¹) && a.generators.all (visible b)

theorem subset (a b : GeneratorCoset G) (h : contained a b) :
    a.solutions ⊆ b.solutions := by
  rw [contained, Bool.and_eq_true, List.all_eq_true] at h
  have he : listGroup a.generators ≤ listGroup b.generators :=
    (Subgroup.closure_le _).mpr fun _ hx => visible_mem b (h.2 _ hx)
  intro x hx
  have hm := (listGroup b.generators).mul_mem (he hx) (visible_mem b h.1)
  rwa [← mul_assoc, inv_mul_cancel_right] at hm

def singleton (a : GeneratorCoset G) : Bool := a.generators.all fun x => decide (x = 1)

theorem only_rep (a : GeneratorCoset G) (h : singleton a) {x : G} (hx : x ∈ a.solutions) :
    x = a.rep := by
  simp only [singleton, List.all_eq_true, decide_eq_true_eq] at h
  have he : listGroup a.generators ≤ ⊥ :=
    (Subgroup.closure_le _).mpr fun y hy => h y hy
  exact mul_inv_eq_one.mp (he hx)

def apart (a b : GeneratorCoset G) : Bool :=
  (singleton a && singleton b) && decide (a.rep ≠ b.rep)

theorem disjoint (a b : GeneratorCoset G) (h : apart a b) :
    a.solutions ∩ b.solutions = ∅ := by
  simp only [apart, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Set.eq_empty_iff_forall_notMem.mpr fun _ hx =>
    h.2 ((only_rep a h.1.1 hx.1).symm.trans (only_rep b h.1.2 hx.2))

/-- The outer option marks whether a decision was reached. -/
def check (a b : GeneratorCoset G) : Option (Option (GeneratorCoset G)) :=
  if contained a b then some (some a)
  else if contained b a then some (some b)
  else if apart a b then some none
  else none

theorem sound (a b : GeneratorCoset G) {r : Option (GeneratorCoset G)}
    (h : check a b = some r) :
    (GeneratorCoset.interpret r).solutions = a.solutions ∩ b.solutions ∧
      ∀ c, r = some c → c = a ∨ c = b := by
  unfold check at h
  split at h
  · cases Option.some.inj h
    exact ⟨(Set.inter_eq_left.mpr (subset a b ‹_›)).symm, fun _ e => Or.inl (Option.some.inj e).symm⟩
  split at h
  · cases Option.some.inj h
    exact ⟨(Set.inter_eq_right.mpr (subset b a ‹_›)).symm, fun _ e => Or.inr (Option.some.inj e).symm⟩
  split at h
  · cases Option.some.inj h
    exact ⟨(disjoint a b ‹_›).symm, fun _ e => by contradiction⟩
  contradiction

/-- A reserve for two directional scans and the singleton tests.
Each comparison and group operation counts once. -/
def charge (a b : GeneratorCoset G) : ℕ :=
  16 * ((a.generators.length + 1) * (b.generators.length + 1))

end Quick

namespace Input

variable {d : ℕ} (x : Input d)

def quick : Option x.Reply := Quick.check x.left x.right

theorem quick_good {r : x.Reply} (h : x.quick = some r) : x.Good r := by
  have hs := Quick.sound x.left x.right h
  refine ⟨hs.1, ?_⟩
  intro c hc
  rcases hs.2 c hc with rfl | rfl
  · exact x.compact.2.2.1
  · exact x.compact.2.2.2

theorem quick_charge : Quick.charge x.left x.right ≤ (x.degree + 2) ^ 8 := by
  let n := x.degree
  have hs {k : ℕ} (hk : k ≤ n ^ 2) : k + 1 ≤ (n + 2) ^ 2 := by
    have he : (n + 2) ^ 2 = n ^ 2 + (4 * n + 4) := by ring
    omega
  rw [show 8 = 4 + (2 + 2) from rfl, Nat.pow_add, Nat.pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_left 2 n) 4)
    (Nat.mul_le_mul (hs x.compact.2.2.1) (hs x.compact.2.2.2))

end Input

end GI.Faithful
