module

public import GITheory.Bound.Small.Cosets
public import GITheory.Bound.Intersection.Inputs

@[expose] public section

/-!
# Coset intersection from a bounded relative index

Search the orbit of the second subgroup under the generators of the
first. A matching orbit representative gives a point in both input
cosets. The Schreier list generates the entire homogeneous intersection.
The outer option distinguishes exceeding the cap from an empty answer.
-/

namespace GI.Faithful.Relative

open GI.Sift GI.Tables

variable {G : Type} [Group G] (a b : GeneratorCoset G)

abbrev subgroup (a : GeneratorCoset G) := listGroup a.generators

abbrev Good (r : Option (GeneratorCoset G)) :=
  (GeneratorCoset.interpret r).solutions = a.solutions ∩ b.solutions

noncomputable def index := (subgroup b).relIndex (subgroup a)

variable [DecidablePred (· ∈ subgroup b)] (l : List G)

def witness (g : G) := decide (g * a.rep * b.rep⁻¹ ∈ subgroup b)

def finish : Option (GeneratorCoset G) :=
  (l.find? (witness a b)).map fun r =>
    ⟨schreierList (action (subgroup b)) (origin (subgroup b)) a.generators l,r * a.rep⟩

theorem transfers (r x : G) (h : r * (x * a.rep⁻¹)⁻¹ ∈ subgroup b)
    (hx : x ∈ b.solutions) : witness a b r = true := by
  apply decide_eq_true
  simpa [mul_assoc] using (subgroup b).mul_mem h (show x * b.rep⁻¹ ∈ subgroup b from hx)

theorem finish_good (h : Bounded.Transversal (action (subgroup b)) (origin (subgroup b))
    a.generators l) : Good a b (finish a b l) := by
  unfold finish
  cases he : l.find? (witness a b) with
  | none =>
    change ∅ = a.solutions ∩ b.solutions
    symm
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨r,hr,heq⟩ := h.complete _ hx.1
    exact List.find?_eq_none.mp he r hr (transfers a b r x ((same _ _ _).mp heq) hx.2)
  | some r =>
    have hr := h.inside r (List.mem_of_find?_eq_some he)
    have hm : r * a.rep ∈ a.solutions ∩ b.solutions :=
      ⟨(mul_mem_rightSet _ _ _).mpr hr,show r * a.rep * b.rep⁻¹ ∈ subgroup b from
        of_decide_eq_true (show witness a b r = true from List.find?_some he)⟩
    change RightSet (listGroup (schreierList _ _ _ _)) (r * a.rep) = _
    rw [Bounded.schreier_correct h,stabilizer]
    exact (rightSet_inter _ _ _ _ _ hm).symm

variable (cap : ℕ)

def scan : Option (Option (GeneratorCoset G)) :=
  (Bounded.representatives (action (subgroup b)) (origin (subgroup b)) a.generators cap).map
    (finish a b)

theorem scan_good {r : Option (GeneratorCoset G)} (h : scan a b cap = some r) :
    Good a b r ∧ index a b ≤ cap ∧
      ∀ z, r = some z → z.generators.length ≤ cap * (2 * a.generators.length) := by
  obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hlen,ht⟩ := Bounded.representatives_valid hl
  refine ⟨finish_good _ _ _ ht,necessary _ _ hl,?_⟩
  intro z hz
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp hz
  rw [schreierList_length]
  exact Nat.mul_le_mul_right _ hlen

theorem scan_complete [Finite G] (h : index a b ≤ cap) :
    ∃ r, scan a b cap = some r := by
  obtain ⟨l,hl⟩ := complete (subgroup b) a.generators h
  exact ⟨finish a b l,Option.map_eq_some_iff.mpr ⟨l,hl,rfl⟩⟩

end GI.Faithful.Relative
