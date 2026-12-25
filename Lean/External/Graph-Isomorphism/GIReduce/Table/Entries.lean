module

public import GIReduce.Table.Question

@[expose] public section

/-!
# Explicit compatible tables from two strings

Every entry contains a list of generators and a representative, or is
empty. A Schreier list gives the stabilizer of the source point. An orbit
search supplies the transporter. The tables need no membership oracle.
-/

namespace GI.Tables

open GI.Faithful

variable {G : Type} [Group G] {d s x : ℕ}

abbrev Answer (G : Type) := Option (GeneratorCoset G)

def entries (a : Fin x → Fin x → Answer G) : Table G (Fin x) :=
  fun i j => (GeneratorCoset.interpret (a i j)).solutions

structure Input (G : Type) [Group G] where
  rows : ℕ
  action : RightAction G (Fin rows)
  cell : Fin rows → Fin rows → Answer G
  compatible : Compatible action (entries cell)

namespace Input

variable (t : Input G)

def solutions : Set G := Matches t.action (entries t.cell)

def Good (s : ℕ) (a : Answer G) : Prop :=
  (GeneratorCoset.interpret a).solutions = t.solutions ∧
    ∀ b, a = some b → b.generators.length ≤ s ^ 2

end Input

variable (R : Numbered d s G) (ρ : RightAction G (Fin x))

def transporter (i j : Fin x) : Answer G :=
  ((Sift.orbitReps ρ i R.gens).find? fun g => decide (ρ.act i g = j)).map
    fun z => ⟨Sift.stabilizerList ρ i R.gens, z⟩

theorem transporter_exact (i j : Fin x) :
    (GeneratorCoset.interpret (transporter R ρ i j)).solutions = {g | ρ.act i g = j} := by
  unfold transporter
  cases h : (Sift.orbitReps ρ i R.gens).find? (fun g => decide (ρ.act i g = j)) with
  | none =>
    ext g
    change False ↔ ρ.act i g = j
    obtain ⟨z, hz, he⟩ := Sift.orbitReps_complete ρ i R.gens
      (show g ∈ listGroup R.gens by rw [R.generated]; exact Subgroup.mem_top _)
    exact iff_of_false id fun hg => (List.find?_eq_none.mp h z hz) (decide_eq_true (he.trans hg))
  | some z =>
    have hz := List.find?_some h
    rw [decide_eq_true_eq] at hz
    change RightSet (listGroup (Sift.stabilizerList ρ i R.gens)) z = _
    rw [Sift.stabilizerList_correct, R.generated, top_inf_eq]
    ext g
    rw [mem_rightSet, RightAction.mem_stabilizer, RightAction.act_mul]
    change ρ.act (ρ.act i g) z⁻¹ = i ↔ ρ.act i g = j
    rw [← hz, RightAction.act_eq_iff, inv_inv, eq_comm]

def stringEntry (a b : Fin x → ℕ) (i j : Fin x) : Answer G :=
  if a i = b j then transporter R ρ i j else none

theorem stringEntry_exact (a b : Fin x → ℕ) :
    entries (stringEntry R ρ a b) = stringTable ρ a b := by
  funext i j
  rw [entries, stringEntry, stringTable]
  split
  · rw [transporter_exact]
    exact Set.ext fun _ => (and_iff_left ‹a i = b j›).symm
  · exact Set.ext fun _ => iff_of_false id fun h => ‹a i ≠ b j› h.2

theorem stringEntry_length (a b : Fin x → ℕ) (i j : Fin x) {z : GeneratorCoset G}
    (he : stringEntry R ρ a b i j = some z) :
    z.generators.length ≤ x * (2 * R.gens.length) := by
  rw [stringEntry] at he
  split at he
  · rw [transporter, Option.map_eq_some_iff] at he
    obtain ⟨_, _, rfl⟩ := he
    simpa using Sift.stabilizerList_length ρ i R.gens
  contradiction

def string (a b : Fin x → ℕ) : Input G where
  rows := x
  action := ρ
  cell := stringEntry R ρ a b
  compatible := (stringEntry_exact R ρ a b).symm ▸ stringTable_compatible ρ a b

theorem string_solutions (a b : Fin x → ℕ) :
    (string R ρ a b).solutions = Matches ρ (stringTable ρ a b) := by
  rw [Input.solutions, string, stringEntry_exact]

theorem equal_string (a : Fin x → ℕ) :
    (string R ρ a a).solutions = (ρ.colorStabilizer a : Set G) :=
  (string_solutions R ρ a a).trans (stringTable_self ρ a)

def generators (a : Answer G) : List G := (a.map GeneratorCoset.generators).getD []

theorem string_generators (a : Fin x → ℕ) {r : Answer G}
    (hr : (string R ρ a a).Good s r) :
    listGroup (generators r) = ρ.colorStabilizer a := by
  have he := hr.1.trans (string_solutions R ρ a a)
  cases r with
  | none =>
    rw [stringTable_self] at he
    exact False.elim ((show (1 : G) ∉ (GeneratorCoset.interpret (none : Answer G)).solutions
      from id) (he.symm ▸ (ρ.colorStabilizer a).one_mem))
  | some b =>
    exact (stringTable_answer ρ a a (listGroup b.generators) b.rep he).1

theorem generators_length {t : Input G} {r : Answer G} (hr : t.Good s r) :
    (generators r).length ≤ s ^ 2 := by
  cases r with
  | none => exact Nat.zero_le _
  | some b => exact hr.2 b rfl

end GI.Tables
