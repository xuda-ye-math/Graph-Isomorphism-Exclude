module

public import GIReduce.Table.Fibers.Multiplicity
public import GITheory.Table.BoundedWork

@[expose] public section

/-!
# Bounded search through subset orbits

A failed attempt supplies no mathematical answer. A successful attempt
supplies all generators of the stabilizer. The sufficient binomial test
is independent of every subgroup computed along the path.
-/

namespace GI.Tables.Fibers

open GI.Faithful

variable {G : Type} [Group G] {d s n : ℕ} (R : Numbered d s G)
    (ρ : RightAction G (Fin n)) (c : Fin n → ℕ) (cap : ℕ)

def step (i : Fin n) (l : List G) : Option (List G) :=
  (Bounded.stabilize (action R ρ i) (fiber R ρ c i) l cap).map (compress R)

theorem step_iff (i : Fin n) (l : List G) {z : List G} (h : step R ρ c cap i l = some z) :
    z.length ≤ s ^ 2 ∧ ∀ g, g ∈ listGroup z ↔ g ∈ listGroup l ∧ fixes R ρ c i g := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨compress_length R a, fun g => ?_⟩
  rw [compress_exact, (Bounded.stabilize_correct ha).1, Subgroup.mem_inf, fixes_iff]

theorem step_success (i : Fin n) (l : List G) (h : binomial R ρ c i ≤ cap) :
    ∃ z, step R ρ c cap i l = some z := by
  obtain ⟨a, ha⟩ := Bounded.stabilize_complete fun m => le_trans (search_bound R ρ c i l m) h
  exact ⟨_, Option.map_eq_some_iff.mpr ⟨a, ha, rfl⟩⟩

def attempt : List (Fin n) → List G → Option (List G)
  | [], l => some l
  | i :: js, l => (step R ρ c cap i l).bind (attempt js)

theorem attempt_spec (js : List (Fin n)) (l : List G) (hl : l.length ≤ s ^ 2)
    {z : List G} (h : attempt R ρ c cap js l = some z) :
    z.length ≤ s ^ 2 ∧
      ∀ g, g ∈ listGroup z ↔ g ∈ listGroup l ∧ ∀ i ∈ js, fixes R ρ c i g := by
  induction js generalizing l with
  | nil =>
    cases Option.some.inj h
    exact ⟨hl, by simp⟩
  | cons i js ih =>
    obtain ⟨a, ha, he⟩ := Option.bind_eq_some_iff.mp h
    have hs := step_iff R ρ c cap i l ha
    have ht := ih a hs.1 he
    exact ⟨ht.1, fun g => by rw [ht.2, hs.2, List.forall_mem_cons, and_assoc]⟩

theorem attempt_success (h : ∀ i, binomial R ρ c i ≤ cap) (js : List (Fin n)) (l : List G) :
    ∃ z, attempt R ρ c cap js l = some z := by
  induction js generalizing l with
  | nil => exact ⟨_, rfl⟩
  | cons i js ih =>
    obtain ⟨a, ha⟩ := step_success R ρ c cap i l (h i)
    obtain ⟨z, hz⟩ := ih a
    exact ⟨z, Option.bind_eq_some_iff.mpr ⟨a, ha, hz⟩⟩

def capped := attempt R ρ c cap (List.finRange n) (compress R R.gens)

theorem capped_spec {z : List G} (h : capped R ρ c cap = some z) :
    listGroup z = ρ.colorStabilizer c ∧ z.length ≤ s ^ 2 := by
  have hs := attempt_spec R ρ c cap (List.finRange n) _ (compress_length R R.gens) h
  refine ⟨?_, hs.1⟩
  ext g
  rw [hs.2, compress_exact, R.generated, ← all_iff R]
  exact ⟨fun he i => he.2 i (List.mem_finRange _), fun he => ⟨Subgroup.mem_top _, fun i _ => he i⟩⟩

theorem capped_success (h : ∀ i, binomial R ρ c i ≤ cap) :
    ∃ z, capped R ρ c cap = some z :=
  attempt_success _ _ _ _ h _ _

/-- The actual work up to failure or completion. -/
def visits : List (Fin n) → List G → ℕ
  | [], _ => 0
  | i :: js, l =>
    Bounded.work (action R ρ i) (fiber R ρ c i) l cap +
    match step R ρ c cap i l with
    | none => 0
    | some a => visits js a

theorem visits_le (hc : 1 ≤ cap) (js : List (Fin n)) (l : List G) (hl : l.length ≤ s ^ 2) :
    visits R ρ c cap js l ≤ js.length * Bounded.reserve cap (s ^ 2) := by
  induction js generalizing l with
  | nil => simp [visits]
  | cons i js ih =>
    rw [visits, List.length_cons, Nat.succ_mul, Nat.add_comm (_ * Bounded.reserve _ _)]
    apply Nat.add_le_add (Bounded.work_le _ _ _ hc hl)
    split
    · exact Nat.zero_le _
    · exact ih _ (step_iff R ρ c cap i _ ‹_›).1

end GI.Tables.Fibers
