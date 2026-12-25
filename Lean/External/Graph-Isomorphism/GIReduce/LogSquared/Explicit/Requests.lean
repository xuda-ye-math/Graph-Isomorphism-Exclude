module

public import GIReduce.LogSquared.Explicit.Close
public import GITheory.Group.Maps.Actions

@[expose] public section

/-!
# Three requests on a permutation quotient with arbitrary action kernel
-/

namespace GI.LogSquared.Explicit

variable {v : ℕ} {c : Cover (Fin v)}

/-- Compatibility belongs to the quotient table. The lists in a cell store
arbitrary representatives of its generator images. -/
inductive Request (c : Cover (Fin v)) where
  | intersection (a b : GeneratorCoset c.group)
  | table (n : ℕ) (ρ : RightAction c.denote (Fin n)) (cell : Fin n → Fin n → Reply c)
      (law : Compatible ρ (fun i j => projected c (cell i j)))
  | strings (n : ℕ) (ρ : RightAction c.denote (Fin n)) (a b : Fin n → Bits)

def Request.rows : Request c → ℕ
  | .intersection .. => 0
  | .table n .. | .strings n .. => n

def Request.solutions : Request c → Set c.denote
  | .intersection a b => projected c (some a) ∩ projected c (some b)
  | .table _ ρ cell _ => Matches ρ (fun i j => projected c (cell i j))
  | .strings _ ρ a b => {g | ∀ i, a i = b (ρ.act i g)}

variable {n : ℕ} (ρ : RightAction c.denote (Fin n)) (a b : Fin n → Bits)

theorem strings_as_table (cell : Fin n → Fin n → Reply c)
    (h : (fun i j => projected c (cell i j)) = stringTable ρ a b) :
    ∃ law, (Request.table n ρ cell law).solutions =
      (Request.strings (c := c) n ρ a b).solutions := by
  refine ⟨h.symm ▸ stringTable_compatible ρ a b,?_⟩
  simp only [Request.solutions,h]
  exact Set.ext (stringTable_iff ρ a b)

theorem strings_complete (z : GeneratorCoset c.group)
    (h : Complete c (Request.strings (c := c) n ρ a b).solutions (some z)) :
    (∀ i, a i = b (ρ.act i (c.project z.rep))) ∧
    listGroup z.generators = (ρ.colorStabilizer a).comap c.project ∧
    (ρ.comap c.project).toPerm.ker ≤ listGroup z.generators ∧
    z.generators.length ≤ (v+1)^2 := by
  have hw : ∀ i, a i = b (ρ.act i (c.project z.rep)) := h.success.1
  have ht := stringTable_rightSet ρ a b (c.project z.rep)
    ((stringTable_iff ρ a b _).mpr hw)
  have he := h.coset ((Set.ext (stringTable_iff ρ a b)).symm.trans ht)
  refine ⟨hw,he,?_,h.success.2.2.2⟩
  rw [he]
  intro x hx
  exact fun i => congrArg a (((ρ.comap c.project).ker_iff_fixed x).mp hx i).symm

theorem strings_empty (ρ : RightAction c.denote (Fin 0)) (a b : Fin 0 → Bits) :
    (Request.strings (c := c) 0 ρ a b).solutions = Set.univ :=
  Set.eq_univ_of_forall fun _ i => Fin.elim0 i

end GI.LogSquared.Explicit

