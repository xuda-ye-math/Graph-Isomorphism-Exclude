module

public import GITheory.Table.Closure
public import GITheory.Group.Quotient

@[expose] public section

/-!
# Restriction, alignment, and pullback of tables

G1, lemma on aligning and pulling back cosets. In the aligned table the
search space is a subgroup. This keeps the coset restriction in force
even for a table with no rows.
-/

namespace GI

variable {G H X : Type*} [Group G] [Group H] {ρ : RightAction G X}
  {T U : Table G X}

/-- Impose the same extra condition on every entry. -/
def restrictTable (T : Table G X) (S : Set G) : Table G X :=
  fun i j => T i j ∩ S

theorem Compatible.restrict (ht : Compatible ρ T) {S : Set G} (hs : TernaryClosed S) :
    Compatible ρ (restrictTable T S) where
  moves _ _ _ h := ht.moves h.1
  ternary _ _ _ _ _ _ _ hg hh hk :=
    ⟨ht.ternary hg.1 hh.1 hk.1, hs hg.2 hh.2 hk.2⟩

theorem matches_restrict [Nonempty X] (ρ : RightAction G X) (T : Table G X) (S : Set G) :
    Matches ρ (restrictTable T S) = Matches ρ T ∩ S := by
  obtain ⟨x⟩ := ‹Nonempty X›
  ext g
  exact ⟨fun h => ⟨fun i => (h i).1, (h x).2⟩, fun h i => ⟨h.1 i, h.2⟩⟩

theorem Compatible.inter (ht : Compatible ρ T) (hu : Compatible ρ U) :
    Compatible ρ (fun i j => T i j ∩ U i j) where
  moves _ _ _ h := ht.moves h.1
  ternary _ _ _ _ _ _ _ hg hh hk :=
    ⟨ht.ternary hg.1 hh.1 hk.1, hu.ternary hg.2 hh.2 hk.2⟩

theorem matches_inter (ρ : RightAction G X) (T U : Table G X) :
    Matches ρ (fun i j => T i j ∩ U i j) = Matches ρ T ∩ Matches ρ U := by
  ext g
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩

/-- Pull back every entry along a homomorphism, retaining all preimages. -/
def pullTable (f : H →* G) (T : Table G X) : Table H X :=
  fun i j => f ⁻¹' T i j

theorem Compatible.pull (ht : Compatible ρ T) (f : H →* G) :
    Compatible (ρ.comap f) (pullTable f T) where
  moves _ _ _ hg := ht.moves hg
  ternary := by
    intro i i' j j' g h k hg hh hk
    change f (g * h⁻¹ * k) ∈ T i j'
    rw [map_mul, map_mul, map_inv]
    exact ht.ternary hg hh hk

theorem matches_pull (ρ : RightAction G X) (f : H →* G) (T : Table G X) :
    Matches (ρ.comap f) (pullTable f T) = f ⁻¹' Matches ρ T := rfl

/-- Move the original target back by `z⁻¹` when searching the right coset
`D z`. In the new coordinates, column `j` refers to old column `j^z`. -/
def alignTable (ρ : RightAction G X) (T : Table G X) (D : Subgroup G) (z : G) :
    Table D X :=
  fun i j => {d | (d : G) * z ∈ T i (ρ.act j z)}

theorem Compatible.align (ht : Compatible ρ T) (D : Subgroup G) (z : G) :
    Compatible (ρ.comap D.subtype) (alignTable ρ T D z) where
  moves := by
    intro i j d hd
    have he : ρ.act i ((d : G) * z) = ρ.act j z := ht.moves hd
    rw [ρ.act_mul] at he
    exact (ρ.actEquiv z).injective he
  ternary := by
    intro i i' j j' a b c ha hb hc
    have he := ht.ternary ha hb hc
    change ((a : G) * z) * ((b : G) * z)⁻¹ * ((c : G) * z) ∈ T i (ρ.act j' z) at he
    change (a : G) * (b : G)⁻¹ * (c : G) * z ∈ T i (ρ.act j' z)
    simpa [mul_assoc] using he

/-- Unalign one entry. Computing it requires only intersection with the
common coset in the ambient group. -/
theorem alignTable_entry (ρ : RightAction G X) (T : Table G X) (D : Subgroup G)
    (z : G) (i j : X) :
    (fun d : D => (d : G) * z) '' alignTable ρ T D z i j =
      T i (ρ.act j z) ∩ RightSet D z := by
  ext g
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨hd, (mul_mem_rightSet _ _ _).mpr d.2⟩
  · rintro ⟨ht, hg⟩
    refine ⟨⟨g * z⁻¹, hg⟩, ?_, inv_mul_cancel_right _ _⟩
    change g * z⁻¹ * z ∈ T i (ρ.act j z)
    rwa [inv_mul_cancel_right]

theorem matches_align_iff (ρ : RightAction G X) (T : Table G X) (D : Subgroup G)
    (z : G) (d : D) :
    d ∈ Matches (ρ.comap D.subtype) (alignTable ρ T D z) ↔ (d : G) * z ∈ Matches ρ T := by
  change (∀ i, (d : G) * z ∈ T i (ρ.act (ρ.act i (d : G)) z)) ↔
    ∀ i, (d : G) * z ∈ T i (ρ.act i ((d : G) * z))
  simp only [ρ.act_mul]

theorem matches_align (ρ : RightAction G X) (T : Table G X) (D : Subgroup G) (z : G) :
    (fun d : D => (d : G) * z) '' Matches (ρ.comap D.subtype) (alignTable ρ T D z) =
      Matches ρ T ∩ RightSet D z := by
  ext g
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨(matches_align_iff _ _ _ _ _).mp hd, (mul_mem_rightSet _ _ _).mpr d.2⟩
  · rintro ⟨ht, hg⟩
    refine ⟨⟨g * z⁻¹, hg⟩, (matches_align_iff _ _ _ _ _).mpr ?_, inv_mul_cancel_right _ _⟩
    change g * z⁻¹ * z ∈ Matches ρ T
    rwa [inv_mul_cancel_right]

end GI
