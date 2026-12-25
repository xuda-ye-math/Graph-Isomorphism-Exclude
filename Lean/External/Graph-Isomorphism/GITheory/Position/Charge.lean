module

public import GITheory.Position.Weight

@[expose] public section

/-!
# Multiplicative form of the node charge

The capacity of a subgroup uses its actual stabilizer images at all nodes.
Each nonabelian layer consumes at least the order of its simple quotient
raised to the threshold, while an abelian layer cannot increase capacity.
-/

noncomputable section

namespace GI.Position.Forest

universe u

variable {S : Type u} {X ι : Type*} [Group S] {D : Slots S X} [Fintype ι] (F : Forest D ι)
  (w : ι → ℕ) {t : ℕ}

def capacity (K : Subgroup S) : ℕ := ∏ i, (F.obs i).size K ^ w i

theorem capacity_pos (K : Subgroup S) : 0 < F.capacity w K :=
  Finset.prod_pos fun i _ => Nat.pow_pos ((F.obs i).size_pos K)

theorem capacity_mono {A B : Subgroup S} (h : A ≤ B) : F.capacity w A ≤ F.capacity w B :=
  Finset.prod_le_prod fun i _ => Nat.pow_le_pow_left ((F.obs i).size_mono h) _

theorem charge {A B : Subgroup S} (h : A ≤ B) (m : ℕ) (hm : 0 < m)
    (I : Finset ι) (hw : t ≤ ∑ i ∈ I, w i)
    (he : ∀ i ∈ I, (F.obs i).size A * m ≤ (F.obs i).size B) :
    F.capacity w A * m ^ t ≤ F.capacity w B := by
  classical
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm hw)).trans
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.univ_inter I,
    ← Finset.prod_ite_mem, capacity, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  intro i _
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (he i hi) _
  · rw [ite_eq_right hi, Nat.mul_one]
    exact Nat.pow_le_pow_left ((F.obs i).size_mono h) _

variable [Fintype X] [Finite S]

/-- We keep the subnormality condition for the special-node weights. -/
def Admissible (t : ℕ) (sub : Subgroup S → Prop) : Prop :=
  ∀ (B : Subgroup S), sub B → ∀ (T : Type u) [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    (p : B →* T) (L : Lift p), D.kernel t ≤ p.ker.map B.subtype →
    t ≤ ∑ i ∈ F.marks (L.J.map B.subtype), w i

theorem basic_admissible (t : ℕ) (sub : Subgroup S → Prop) :
    F.Admissible (fun i => min t (F.region i).card) t sub := by
  intro B _ T _ _ _ p L hk
  exact F.weight L hk

theorem step {sub : Subgroup S → Prop} (hw : F.Admissible w t sub)
    {B : Subgroup S} (hs : sub B) {T : Type u} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    (p : B →* T) (hp : Function.Surjective p) (hk : D.kernel t ≤ p.ker.map B.subtype) :
    F.capacity w (p.ker.map B.subtype) * Nat.card T ^ t ≤ F.capacity w B := by
  obtain ⟨L⟩ := exists_lift hp
  have : Finite T := Finite.of_surjective p hp
  exact F.charge w (Subgroup.map_subtype_le p.ker) _ Nat.card_pos _
    (hw B hs T p L hk) fun i hi => (F.index_mark L hi).le

end GI.Position.Forest
