module

public import GIReduce.Table.Fibers.Action

@[expose] public section

/-!
# Iterated fiber stabilizers

The original orbit partition remains fixed. Current generators are
recompressed on the faithful domain after every step. A constant orbit
costs no subgroup computation, and a unique color needs just a point
stabilizer on the row domain.
-/

namespace GI.Tables.Fibers

open GI.Faithful

variable {G : Type} [Group G] {d s n : ℕ} (R : Numbered d s G)
    (ρ : RightAction G (Fin n)) (c : Fin n → ℕ)

def member : List G → G → Bool :=
  letI := R.injective.decidableEq
  Sift.fastMember (RightAction.ofPerm R.action) (List.finRange s)

theorem member_spec : MembershipSpec (member R) := by
  let := R.injective.decidableEq
  apply Sift.fastMember_correct _ _ _ List.mem_finRange
  rw [RightAction.toPerm_ofPerm]
  exact R.injective

def compress (l : List G) := compressWith (member R) l

theorem compress_exact (l : List G) : listGroup (compress R l) = listGroup l :=
  listGroup_compressWith (member_spec R) l

theorem compress_length (l : List G) : (compress R l).length ≤ s ^ 2 := by
  let := Finite.of_injective R.action R.injective
  have h := compressWith_length R.action R.injective (member_spec R) l
  rw [Nat.card_fin] at h
  rw [Nat.pow_two]
  exact h

variable (i : Fin n)

def raw (l : List G) : List G :=
  if Constant R ρ c i then l
  else if Unique R ρ c i then Sift.stabilizerList ρ i l
  else Sift.stabilizerList (action R ρ i) (fiber R ρ c i) l

theorem raw_iff (l : List G) (g : G) :
    g ∈ listGroup (raw R ρ c i l) ↔ g ∈ listGroup l ∧ fixes R ρ c i g := by
  unfold raw
  split
  · exact (and_iff_left (constant_fixes R ρ c i ‹_› g)).symm
  split
  · rw [Sift.stabilizerList_correct, Subgroup.mem_inf, unique_iff R ρ c i ‹_›]
  · rw [Sift.stabilizerList_correct, Subgroup.mem_inf, fixes_iff]

def narrow (l : List G) := compress R (raw R ρ c i l)

theorem narrow_iff (l : List G) (g : G) :
    g ∈ listGroup (narrow R ρ c i l) ↔ g ∈ listGroup l ∧ fixes R ρ c i g := by
  rw [narrow, compress_exact, raw_iff]

def process : List (Fin n) → List G → List G
  | [], l => l
  | j :: js, l => process js (narrow R ρ c j l)

theorem process_iff (js : List (Fin n)) (l : List G) (g : G) :
    g ∈ listGroup (process R ρ c js l) ↔ g ∈ listGroup l ∧ ∀ j ∈ js, fixes R ρ c j g := by
  induction js generalizing l with
  | nil => simp [process]
  | cons j js ih =>
    rw [process, ih, narrow_iff, List.forall_mem_cons, and_assoc]

theorem process_length (js : List (Fin n)) (l : List G) (hl : l.length ≤ s ^ 2) :
    (process R ρ c js l).length ≤ s ^ 2 := by
  induction js generalizing l with
  | nil => exact hl
  | cons j js ih => exact ih _ (compress_length _ _)

def solve := process R ρ c (List.finRange n) (compress R R.gens)

theorem solve_exact : listGroup (solve R ρ c) = ρ.colorStabilizer c := by
  ext g
  rw [solve, process_iff, compress_exact, R.generated, ← all_iff R]
  exact ⟨fun h j => h.2 j (List.mem_finRange _), fun h => ⟨Subgroup.mem_top _, fun j _ => h j⟩⟩

theorem solve_length : (solve R ρ c).length ≤ s ^ 2 :=
  process_length _ _ _ _ _ (compress_length _ _)

end GI.Tables.Fibers
