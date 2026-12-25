module

public import GIReduce.Table.Fibers.Cost
public import GIReduce.Table.ViaTables

@[expose] public section

/-!
# Elementary payload stabilizers

No hypothesis on composition factors or external group algorithms is used.
The orbit lengths bound the charged running time. Exactness holds for all
payloads, including ones where the elementary bound would be too large.
-/

namespace GI.Graph.Payload

open GI.Faithful GI.Tables GI.Bound

variable (w : Payload)

def unrestricted : Numbered (w.p + w.x) (w.p + w.x) w.baseGroup :=
  w.base (GammaHat.of_injective w.pairedAction w.paired_injective
    (GammaHat.perm (by rw [Fintype.card_fin])))

def threshold (d : ℕ) := d * loglogUp d + Nat.log 2 w.size

def Eligible (d : ℕ) : Prop :=
  Fibers.Eligible w.unrestricted w.rowAction w.body.2 (w.threshold d)

instance (d : ℕ) : Decidable (w.Eligible d) :=
  inferInstanceAs (Decidable (Fibers.Eligible w.unrestricted w.rowAction w.body.2 (w.threshold d)))

variable {d : ℕ}

theorem eligible_of_rows (h : w.x ≤ w.threshold d) : w.Eligible d :=
  Fibers.all_eligible _ _ _ h

theorem eligible_of_short (h : w.x ≤ d) : w.Eligible d :=
  w.eligible_of_rows (le_trans h (le_trans (Nat.le_mul_of_pos_right _ (loglogUp_pos _))
    (Nat.le_add_right _ _)))

theorem threshold_bound : 2 ^ w.threshold d ≤ (Scales.mk d).F * w.size := by
  have hn := w.min_size
  rw [threshold, Nat.pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))

def byFibers (e : ℕ) : List (PermPair w.p w.x) × ℕ :=
  let z := Fibers.charged w.unrestricted w.rowAction w.body.2 e w.size
  (z.1.map w.baseGroup.subtype, z.2)

variable (e : ℕ)

theorem byFibers_exact : listGroup (w.byFibers e).1 = w.answer := by
  simp only [byFibers, Fibers.charged_eq, listGroup_map, Fibers.solve_exact, w.solution_map]

theorem byFibers_length : (w.byFibers e).1.length ≤ (w.p + w.x) ^ 2 := by
  simp only [byFibers, Fibers.charged_eq, List.length_map]
  exact Fibers.solve_length _ _ _

def fiberWork (e : ℕ) : Monomial := ⟨7 + 2 * e, 7 + 2 * e⟩

theorem byFibers_cost (h : w.Eligible d) :
    (w.byFibers e).2 ≤ (fiberWork e).eval (Scales.mk d).F w.size := by
  let sc := Scales.mk d
  let D := sc.F * w.size
  have hw : w.size ≤ D := Nat.le_mul_of_pos_left _ sc.F_pos
  have hn := w.min_size
  have hg := w.size_inputs
  have hl : w.unrestricted.gens.length = w.body.1.length := w.base_length _
  change _ ≤ sc.F ^ (7 + 2 * e) * w.size ^ (7 + 2 * e)
  rw [← Nat.mul_pow]
  exact Fibers.charged_cost w.unrestricted w.rowAction w.body.2 e
    (le_trans hn hw) hw (by omega) (by omega) (by omega) (w.threshold_bound (d := d)) h

theorem byFibers_budget (h : w.Eligible d) :
    (w.byFibers e).2 ≤ Budget 1 (fiberWork e).param (4 * (fiberWork e).size) w.encode.length d :=
  w.to_budget (a := fiberWork e) (d := d) (cost := (w.byFibers e).2) (w.byFibers_cost e h)

end GI.Graph.Payload
