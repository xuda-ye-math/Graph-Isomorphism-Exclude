module

public import GIReduce.Table.Fibers.Capped
public import GIReduce.Table.Fibers.Payload

@[expose] public section

/-!
# Sufficient conditions for a successful bounded search

The count can be local to an orbit. Either a color or its complement may
be small there. In particular a fixed upper bound on every global color
multiplicity works with no upper bound on the number of rows.
-/

namespace GI.Tables.Fibers

open GI.Faithful

variable {G : Type} [Group G] {d s n : ℕ} (R : Numbered d s G)
    (ρ : RightAction G (Fin n)) (c : Fin n → ℕ) (i : Fin n)

theorem count_constant (h : Constant R ρ c i) : count R ρ c i = (points R ρ i).card := by
  have he : support (fiber R ρ c i) = Finset.univ := by
    ext j
    simp [support, fiber, h j]
  rw [count, he, Finset.card_univ, Fintype.card_coe]

theorem count_unique (h : Unique R ρ c i) : count R ρ c i ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro j hj k hk
  have hj' := h j (of_decide_eq_true (Finset.mem_filter.mp hj).2)
  have hk' := h k (of_decide_eq_true (Finset.mem_filter.mp hk).2)
  exact Subtype.ext (hj'.symm.trans hk')

end GI.Tables.Fibers

namespace GI.Graph.Payload

open GI.Faithful GI.Tables GI.Bound

variable (w : Payload)

/-- k is a fixed choice of additional polynomial exponent. -/
def cap (d k : ℕ) := (Scales.mk d).F * w.size ^ (k + 1)

theorem size_le_cap (d k : ℕ) : w.size ≤ w.cap d k :=
  le_trans (Nat.le_self_pow (by omega) _) (Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos)

theorem min_cap (d k : ℕ) : 16 ≤ w.cap d k := le_trans w.min_size (w.size_le_cap d k)

def bounded (d k : ℕ) : Option (List (PermPair w.p w.x)) :=
  (Fibers.capped w.unrestricted w.rowAction w.body.2 (w.cap d k)).map
    (List.map w.baseGroup.subtype)

variable {d k : ℕ}

theorem bounded_spec {l : List (PermPair w.p w.x)} (h : w.bounded d k = some l) :
    listGroup l = w.answer ∧ l.length ≤ (w.p + w.x) ^ 2 := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  have hs := Fibers.capped_spec _ _ _ _ ha
  rw [listGroup_map, hs.1, w.solution_map, List.length_map]
  exact ⟨rfl, hs.2⟩

def BinomialBound (d k : ℕ) : Prop :=
  ∀ i, Fibers.binomial w.unrestricted w.rowAction w.body.2 i ≤ w.cap d k

theorem bounded_success (h : w.BinomialBound d k) : ∃ l, w.bounded d k = some l := by
  obtain ⟨a, ha⟩ := Fibers.capped_success _ _ _ _ h
  exact ⟨_, Option.map_eq_some_iff.mpr ⟨a, ha, rfl⟩⟩

def LocalMultiplicity (k : ℕ) (i : Fin w.x) : Prop :=
  let m := (Fibers.points w.unrestricted w.rowAction i).card
  let a := Fibers.count w.unrestricted w.rowAction w.body.2 i
  a ≤ k + 1 ∨ m - a ≤ k + 1

theorem of_local_multiplicity (d : ℕ) (i : Fin w.x) (h : w.LocalMultiplicity k i) :
    Fibers.binomial w.unrestricted w.rowAction w.body.2 i ≤ w.cap d k := by
  have hw := w.size_inputs
  have hn := w.min_size
  exact le_trans (Fibers.fixed_bound _ _ _ _ (by omega : w.x ≤ w.size) (by omega) h)
    (Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos)

def Multiplicity (K : ℕ) : Prop :=
  ∀ i, (Finset.univ.filter fun j => w.body.2 i = w.body.2 j).card ≤ K

theorem binomial_of_multiplicity (d : ℕ) (h : w.Multiplicity (k + 1)) :
    w.BinomialBound d k :=
  fun i => w.of_local_multiplicity d i
    (Or.inl (le_trans (Fibers.count_le_frequency _ _ _ i) (h i)))

theorem of_short_orbit (k : ℕ) (i : Fin w.x)
    (h : (Fibers.points w.unrestricted w.rowAction i).card ≤ w.threshold d) :
    Fibers.binomial w.unrestricted w.rowAction w.body.2 i ≤ w.cap d k :=
  le_trans (Nat.choose_le_two_pow _ _) (le_trans (Nat.pow_le_pow_right (by decide) h)
    (le_trans w.threshold_bound (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _))))

theorem binomial_of_eligible (k : ℕ) (h : w.Eligible d) : w.BinomialBound d k := by
  intro i
  rcases h i with hc | hu | ho
  · apply w.of_local_multiplicity
    right
    rw [Fibers.count_constant _ _ _ _ hc]
    omega
  · exact w.of_local_multiplicity d i
      (Or.inl (le_trans (Fibers.count_unique _ _ _ _ hu) (by omega)))
  · exact w.of_short_orbit k i ho

theorem failure (h : w.bounded d k = none) :
    ¬ w.Eligible d ∧ ¬ w.Multiplicity (k + 1) := by
  have hn : ¬ w.BinomialBound d k := by
    intro he
    obtain ⟨l, hl⟩ := w.bounded_success he
    rw [h] at hl
    contradiction
  exact ⟨fun he => hn (w.binomial_of_eligible k he), fun he => hn (w.binomial_of_multiplicity d he)⟩

end GI.Graph.Payload
