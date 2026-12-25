module

public import GITheory.Bound.Intersection.Inputs
public import Mathlib.Data.List.Dedup

@[expose] public section

/-!
# Constructive small-domain enumeration

No membership routine is needed. Starting at the identity, insert the
generators, all inverses and all pairwise products, removing duplicates
after every round. Either the generated subgroup has been reached or the
length grows strictly. A supplied upper bound on the group order suffices.
-/

namespace GI.Faithful.Enumeration

variable {G : Type*} [Group G] [DecidableEq G]

def raw (gens xs : List G) : List G :=
  1 :: (gens ++ (xs ++ (xs.map Inv.inv ++ xs.flatMap (fun x => xs.map (x * ·)))))

omit [DecidableEq G] in
theorem mem_raw {gens xs : List G} {x : G} :
    x ∈ raw gens xs ↔ x = 1 ∨ x ∈ gens ∨ x ∈ xs ∨
      (∃ y ∈ xs, y⁻¹ = x) ∨ ∃ y ∈ xs, ∃ z ∈ xs, y * z = x := by
  simp only [raw, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap]

def words (gens : List G) : ℕ → List G
  | 0 => [1]
  | n + 1 => (raw gens (words gens n)).dedup

theorem nodup (gens : List G) (n : ℕ) : (words gens n).Nodup := by
  cases n with
  | zero => simp [words]
  | succ n => exact List.nodup_dedup _

theorem increasing (gens : List G) (n : ℕ) : words gens n ⊆ words gens (n + 1) := by
  intro x hx
  rw [words, List.mem_dedup, mem_raw]
  exact Or.inr (Or.inr (Or.inl hx))

theorem sound (gens : List G) (n : ℕ) : ∀ x ∈ words gens n, x ∈ listGroup gens := by
  induction n with
  | zero =>
    rintro x hx
    rw [words, List.mem_singleton] at hx
    exact hx.symm ▸ (listGroup gens).one_mem
  | succ n ih =>
    intro x hx
    rw [words, List.mem_dedup, mem_raw] at hx
    rcases hx with rfl | h | h | ⟨y, hy, rfl⟩ | ⟨y, hy, z, hz, rfl⟩
    · exact (listGroup gens).one_mem
    · exact Subgroup.subset_closure h
    · exact ih _ h
    · exact (listGroup gens).inv_mem (ih _ hy)
    · exact (listGroup gens).mul_mem (ih _ hy) (ih _ hz)

omit [DecidableEq G] in
theorem closed {gens xs : List G} (h : raw gens xs ⊆ xs) :
    ∀ x ∈ listGroup gens, x ∈ xs := by
  let K : Subgroup G :=
    { carrier := {x | x ∈ xs}
      one_mem' := h (mem_raw.mpr (Or.inl rfl))
      inv_mem' := fun {x} hx =>
        h (mem_raw.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx, rfl⟩)))))
      mul_mem' := fun {x y} hx hy =>
        h (mem_raw.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, y, hy, rfl⟩))))) }
  have he : listGroup gens ≤ K :=
    (Subgroup.closure_le _).mpr (fun _ hx => h (mem_raw.mpr (Or.inr (Or.inl hx))))
  exact fun _ hx => he hx

theorem growth (gens : List G) (n : ℕ) :
    n + 1 ≤ (words gens n).length ∨ ∀ x ∈ listGroup gens, x ∈ words gens n := by
  induction n with
  | zero => exact Or.inl le_rfl
  | succ n ih =>
    have h := increasing gens n
    rcases ih with hl | hc
    · rcases lt_or_ge (words gens n).length (words gens (n + 1)).length with he | he
      · exact Or.inl (Nat.succ_le_of_lt (lt_of_le_of_lt hl he))
      · have hs := ((nodup gens n).subperm h).perm_of_length_le he
        have hs' : raw gens (words gens n) ⊆ words gens n :=
          fun _ hx => hs.symm.subset (List.mem_dedup.mpr hx)
        exact Or.inr fun x hx => h (closed hs' x hx)
    · exact Or.inr fun x hx => h (hc x hx)

variable [Finite G] {B : ℕ}

theorem complete (hb : Nat.card G ≤ B) (gens : List G) (x : G) :
    x ∈ words gens B ↔ x ∈ listGroup gens := by
  refine ⟨sound _ _ _, ?_⟩
  rcases growth gens B with h | h
  · have := (nodup gens B).length_le_natCard
    omega
  · exact h x

def member (bound : ℕ) (gens : List G) (x : G) : Bool := decide (x ∈ words gens bound)

theorem member_spec (hb : Nat.card G ≤ B) : MembershipSpec (member B (G := G)) :=
  fun s x => by rw [member, decide_eq_true_eq, complete hb]

def common (bound : ℕ) (a b : List G) : List G :=
  let ys := words b bound
  (words a bound).filter fun x => decide (x ∈ ys)

theorem common_spec (hb : Nat.card G ≤ B) (a b : List G) :
    listGroup (common B a b) = listGroup a ⊓ listGroup b := by
  have hm (x : G) : x ∈ common B a b ↔ x ∈ listGroup a ⊓ listGroup b := by
    simp only [common, List.mem_filter, decide_eq_true_eq, complete hb, Subgroup.mem_inf]
  exact le_antisymm ((Subgroup.closure_le _).mpr fun x hx => (hm x).mp hx)
    (fun x hx => Subgroup.subset_closure ((hm x).mpr hx))

/-- Search only the left subgroup. The test translates its element into
the right coset and asks membership in the enumerated right subgroup. -/
def witness (bound : ℕ) (a b : GeneratorCoset G) : Option G :=
  let ys := words b.generators bound
  ((words a.generators bound).find? fun x => decide (x * a.rep * b.rep⁻¹ ∈ ys)).map
    (fun x => x * a.rep)

theorem witness_none (hb : Nat.card G ≤ B) (a b : GeneratorCoset G)
    (h : witness B a b = none) : a.solutions ∩ b.solutions = ∅ := by
  simp only [witness, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq,
    complete hb] at h
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  exact h (x * a.rep⁻¹) hx.1 (by rw [inv_mul_cancel_right]; exact hx.2)

theorem witness_some (hb : Nat.card G ≤ B) (a b : GeneratorCoset G) {w : G}
    (h : witness B a b = some w) : w ∈ a.solutions ∩ b.solutions := by
  rw [witness, Option.map_eq_some_iff] at h
  obtain ⟨x, he, rfl⟩ := h
  have hm := List.find?_some he
  exact ⟨(mul_mem_rightSet _ _ _).mpr ((complete hb _ _).mp (List.mem_of_find?_eq_some he)),
    (complete hb _ _).mp (of_decide_eq_true hm)⟩

def solve (bound : ℕ) (a b : GeneratorCoset G) : Option (GeneratorCoset G) :=
  (witness bound a b).map fun w =>
    ⟨compressWith (member bound) (common bound a.generators b.generators), w⟩

theorem solve_exact (hb : Nat.card G ≤ B) (a b : GeneratorCoset G) :
    (GeneratorCoset.interpret (solve B a b)).solutions = a.solutions ∩ b.solutions := by
  unfold solve
  cases h : witness B a b with
  | none => exact (witness_none hb a b h).symm
  | some w =>
    change RightSet (listGroup (compressWith (member B) (common B a.generators b.generators))) w = _
    rw [listGroup_compressWith (member_spec hb), common_spec hb]
    exact (rightSet_inter _ _ _ _ _ (witness_some hb a b h)).symm

variable {d : ℕ} (q : Internal d)

theorem order_bound : Nat.card q.cover.group ≤ q.degree.factorial := by
  apply le_trans q.cover.group.card_le_card_group
  rw [Nat.card_perm, Nat.card_fin]

/-- This also works for an arbitrary denominator by using its complete lifts. -/
def intersection : q.Reply := solve q.degree.factorial q.left q.right

theorem intersection_good : q.Good (intersection q) := by
  refine ⟨solve_exact (order_bound q) _ _, ?_⟩
  intro a ha
  rw [intersection, solve, Option.map_eq_some_iff] at ha
  obtain ⟨w, _, rfl⟩ := ha
  have he := compressWith_length q.cover.group.subtype q.cover.group.subtype_injective
    (member_spec (order_bound q)) (common q.degree.factorial q.left.generators q.right.generators)
  rw [Nat.card_fin] at he
  rw [Nat.pow_two]
  exact he

end GI.Faithful.Enumeration
