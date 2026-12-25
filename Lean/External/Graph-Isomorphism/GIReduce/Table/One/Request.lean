module

public import GIReduce.Table.One.Generators
public import GIReduce.Table.NoExtra
public import GIReduce.Table.Fibers.Solve

@[expose] public section

/-!
# T2. One short intersection for a matched table

The first coset permits independent local witnesses in the matched table.
The second copies one element of the common base into every row and uses
its given action for the outer permutation. Reading the first local
coordinate inverts that copy. Only the final list needs recompression.
-/

namespace GI.Tables

open GI.Faithful

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G)

def shrink (a : Answer G) : Answer G :=
  a.map fun z => ⟨Fibers.compress R z.generators, z.rep⟩

theorem shrink_good {t : Input G} {a : Answer G}
    (ha : (GeneratorCoset.interpret a).solutions = t.solutions) : t.Good s (shrink R a) := by
  cases a with
  | none => exact ⟨ha, fun _ he => by contradiction⟩
  | some z =>
    constructor
    · change RightSet (listGroup (Fibers.compress R z.generators)) z.rep = _
      rw [Fibers.compress_exact]
      exact ha
    · intro b hb
      cases Option.some.inj hb
      exact Fibers.compress_length R _

namespace Input

def whole : GeneratorCoset G := ⟨R.gens, 1⟩

theorem whole_mem (g : G) : g ∈ (whole R).solutions := by
  rw [whole, GeneratorCoset.solutions, R.generated, mem_rightSet]
  exact Subgroup.mem_top _

theorem empty_good (t : Input G) (h : ¬ 1 ≤ t.rows) :
    t.Good s (shrink R (some (whole R))) := by
  apply shrink_good
  ext g
  exact iff_of_true (whole_mem R g) (fun i => False.elim (by have := i.isLt; omega))

theorem failure_good (t : Input G) (h : t.find = none) : t.Good s none :=
  ⟨(t.failure h).symm, fun _ he => by contradiction⟩

namespace Assignment

variable {t : Input G} (a : t.Assignment) (hp : 1 ≤ t.rows) (hd : t.rows ≤ d)

def request : WreathRequest d G where
  q := t.rows
  positive := hp
  short := hd
  left := a.coset
  right := (whole R).project (diagonal t.action)

/-- A diagonal element is entirely determined by its first coordinate. -/
def readBase (t : Input G) (hp : 1 ≤ t.rows) :
    Lifts (diagonal t.action) (listGroup R.gens) where
  pick w := w.base ⟨0, hp⟩
  inside := by
    intro w _
    rw [R.generated]
    exact Subgroup.mem_top _
  maps := by
    rintro _ ⟨x, _, rfl⟩
    rfl
  kernel := []
  kernel_eq := by
    rw [MonoidHom.ker_eq_bot _ (diagonal_injective _ hp), inf_bot_eq]
    apply bot_unique
    exact (Subgroup.closure_le _).mpr (fun _ h => False.elim (List.not_mem_nil h))

def recover (b : (a.request R hp hd).Reply) : Answer G :=
  shrink R ((readBase R t hp).pullAnswer 1 b)

theorem recover_good (b : (a.request R hp hd).Reply)
    (hb : (a.request R hp hd).Good (s := s) b) :
    t.Good s (a.recover R hp hd b) := by
  have he : (GeneratorCoset.interpret b).solutions =
      a.coset.solutions ∩ ((whole R).project (diagonal t.action)).solutions := hb.1
  rw [GeneratorCoset.project_correct] at he
  apply shrink_good
  have hs : (GeneratorCoset.interpret b).solutions ⊆
      (diagonal t.action) '' (whole R).solutions := he ▸ Set.inter_subset_right
  apply ((readBase R t hp).pullAnswer_exact 1 b hs).trans
  ext g
  change g ∈ (whole R).solutions ∧ diagonal t.action g ∈ (GeneratorCoset.interpret b).solutions ↔ _
  rw [he]
  have hm : diagonal t.action g ∈ (diagonal t.action) '' (whole R).solutions :=
    ⟨g, whole_mem R g, rfl⟩
  exact ⟨fun h => (a.diagonal_iff g).mp h.2.1,
    fun h => ⟨whole_mem R g, (a.diagonal_iff g).mpr h, hm⟩⟩

end Assignment

end Input

end GI.Tables
