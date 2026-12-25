module

public import GITheory.Graph.Filter

@[expose] public section

/-!
# Exact extension of one layer

The new vertex permutations are assembled on a disjoint union of the old
and new layers. Conversely, preservation of earlier distances provides
the two restrictions of every allowable larger automorphism.
-/

noncomputable section

namespace GI.Graph

variable {V : Type*} {G : SimpleGraph V} {R : Set V} {k : ℕ}

/-- Inclusions of the two parts of the enlarged vertex set. -/
def oldIn (a : explored G R k) : explored G R (k + 1) :=
  ⟨a.val, explored_succ G R k a.property⟩

def newIn (y : frontier G R k) : explored G R (k + 1) := ⟨y.val, y.property.1⟩

@[simp] theorem oldIn_val (a : explored G R k) : (oldIn a).val = a.val := rfl
@[simp] theorem newIn_val (y : frontier G R k) : (newIn y).val = y.val := rfl

theorem new_not_root (y : frontier G R k) : y.val ∉ R :=
  fun h => y.property.2 (roots_subset G R k h)

theorem parts (x : explored G R (k + 1)) :
    (∃ a : explored G R k, x = oldIn a) ∨ (∃ y : frontier G R k, x = newIn y) := by
  by_cases h : x.val ∈ explored G R k
  · exact Or.inl ⟨⟨x.val, h⟩, rfl⟩
  · exact Or.inr ⟨⟨x.val, x.property, h⟩, rfl⟩

def partition (G : SimpleGraph V) (R : Set V) (k : ℕ) :
    (explored G R k) ⊕ (frontier G R k) ≃ explored G R (k + 1) :=
  Equiv.ofBijective (Sum.elim oldIn newIn) <| by
    constructor
    · rintro (a | y) (b | z) h
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun x : explored G R (k+1) => x.val) h))
      · have e : a.val = z.val := congrArg Subtype.val h
        exact (z.property.2 (e ▸ a.property)).elim
      · have e : y.val = b.val := congrArg Subtype.val h
        exact (y.property.2 (e.symm ▸ b.property)).elim
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun x : explored G R (k+1) => x.val) h))
    · intro x
      rcases parts x with ⟨a, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨.inl a, rfl⟩
      · exact ⟨.inr y, rfl⟩

def merge (p : VertexPair G R k) : Equiv.Perm (explored G R (k + 1)) :=
  (partition G R k).permCongr (p.1.sumCongr p.2)

@[simp] theorem merge_old (p : VertexPair G R k) (a : explored G R k) :
    merge p (oldIn a) = oldIn (p.1 a) := by
  change merge p (partition G R k (.inl a)) = _
  rw [merge, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

@[simp] theorem merge_new (p : VertexPair G R k) (y : frontier G R k) :
    merge p (newIn y) = newIn (p.2 y) := by
  change merge p (partition G R k (.inr y)) = _
  rw [merge, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

def mergeHom (G : SimpleGraph V) (R : Set V) (k : ℕ) :
    VertexPair G R k →* Equiv.Perm (explored G R (k + 1)) where
  toFun := merge
  map_one' := by
    apply Equiv.Perm.ext
    intro x
    rcases parts x with ⟨a, rfl⟩ | ⟨y, rfl⟩ <;> simp
  map_mul' p q := by
    apply Equiv.Perm.ext
    intro x
    rcases parts x with ⟨a, rfl⟩ | ⟨y, rfl⟩ <;> simp

/-- Restricting an automorphism to a side is legitimate by preservation of
the previous distance sublevel set. -/
def restrictOld {σ : Equiv.Perm (explored G R (k + 1))}
    (h : Preserves G R (k + 1) σ) : Equiv.Perm (explored G R k) where
  toFun a := ⟨(σ (oldIn a)).val, (h.earlier (Nat.le_succ k) _).mpr a.property⟩
  invFun a := ⟨(σ.symm (oldIn a)).val, (h.earlier (Nat.le_succ k) _).mp (by
    simp)⟩
  left_inv a := Subtype.ext (congrArg (fun x : explored G R (k+1) => x.val) (σ.symm_apply_apply (oldIn a)))
  right_inv a := Subtype.ext (congrArg (fun x : explored G R (k+1) => x.val) (σ.apply_symm_apply (oldIn a)))

def restrictNew {σ : Equiv.Perm (explored G R (k + 1))}
    (h : Preserves G R (k + 1) σ) : Equiv.Perm (frontier G R k) where
  toFun y := ⟨(σ (newIn y)).val, (σ (newIn y)).property,
    (h.earlier (Nat.le_succ k) _).not.mpr y.property.2⟩
  invFun y := ⟨(σ.symm (newIn y)).val, (σ.symm (newIn y)).property,
    (h.earlier (Nat.le_succ k) _).not.mp (by simpa using y.property.2)⟩
  left_inv y := Subtype.ext (congrArg (fun x : explored G R (k+1) => x.val) (σ.symm_apply_apply (newIn y)))
  right_inv y := Subtype.ext (congrArg (fun x : explored G R (k+1) => x.val) (σ.apply_symm_apply (newIn y)))

theorem merge_restrict {σ : Equiv.Perm (explored G R (k + 1))}
    (h : Preserves G R (k + 1) σ) : merge (restrictOld h, restrictNew h) = σ := by
  apply Equiv.Perm.ext
  intro x
  rcases parts x with ⟨a, rfl⟩ | ⟨y, rfl⟩
  · rw [merge_old]
    rfl
  · rw [merge_new]
    rfl

theorem restrict_mem_filtered {σ : Equiv.Perm (explored G R (k + 1))}
    (h : Preserves G R (k + 1) σ) :
    (restrictOld h, restrictNew h) ∈ (filteredHom (stageGroup G R k)).range := by
  apply (mem_filtered _ _).mpr
  exact ⟨⟨fun a => h.roots (oldIn a), fun a => h.degree (oldIn a),
      fun a b => h.adj (oldIn a) (oldIn b)⟩,
    fun a y => h.adj (oldIn a) (newIn y), fun y => h.degree (newIn y),
    fun y z => h.adj (newIn y) (newIn z)⟩

theorem merge_preserves {p : VertexPair G R k}
    (h : p ∈ (filteredHom (stageGroup G R k)).range) : Preserves G R (k + 1) (merge p) := by
  obtain ⟨ho, hi, hc, he⟩ := (mem_filtered _ _).mp h
  have h₀ := (mem_stageGroup _ _ _ _).mp ho
  constructor
  · intro x
    rcases parts x with ⟨a, rfl⟩ | ⟨y, rfl⟩
    · rw [merge_old]
      exact h₀.roots a
    · rw [merge_new]
      exact iff_of_false (new_not_root _) (new_not_root _)
  · intro x
    rcases parts x with ⟨a, rfl⟩ | ⟨y, rfl⟩
    · rw [merge_old]
      exact h₀.degree a
    · rw [merge_new]
      exact hc y
  · intro x z
    rcases parts x with ⟨a, rfl⟩ | ⟨y, rfl⟩ <;> rcases parts z with ⟨b, rfl⟩ | ⟨t, rfl⟩
    · rw [merge_old, merge_old]
      exact h₀.adj a b
    · rw [merge_old, merge_new]
      exact hi a t
    · rw [merge_new, merge_old]
      exact ⟨fun e => ((hi b y).mp e.symm).symm, fun e => ((hi b y).mpr e.symm).symm⟩
    · rw [merge_new, merge_new]
      exact he y t

/-- Each surviving element produces a permutation of the enlarged vertex set. -/
def enlarge (G : SimpleGraph V) (R : Set V) (k : ℕ) :
    edgeGroup (stageGroup G R k) →* Equiv.Perm (explored G R (k + 1)) :=
  (mergeHom G R k).comp (filteredHom (stageGroup G R k))

/-- Both inclusions are needed to iterate. In particular this states exact
equality of groups, including the next layer's possible transporters. -/
theorem layer_invariant (G : SimpleGraph V) (R : Set V) (k : ℕ) :
    (enlarge G R k).range = stageGroup G R (k + 1) := by
  apply Subgroup.ext
  intro σ
  constructor
  · rintro ⟨g, rfl⟩
    exact merge_preserves (p := filteredHom (stageGroup G R k) g) ⟨g, rfl⟩
  · intro h
    have hh := (mem_stageGroup _ _ _ _).mp h
    obtain ⟨g, hg⟩ := restrict_mem_filtered hh
    refine ⟨g, ?_⟩
    change merge (filteredHom (stageGroup G R k) g) = σ
    rw [hg, merge_restrict]

theorem stage_gammaHat [Finite V] {d : ℕ} (hG : DegreeBound G d) (hR : R.ncard ≤ d)
    (k : ℕ) : GammaHat d (stageGroup G R k) := by
  induction k with
  | zero => exact initial_gammaHat hR
  | succ k ih =>
    rw [← layer_invariant]
    exact GammaHat.of_surjective _ (enlarge G R k).rangeRestrict_surjective
      (edge_gammaHat _ (lift_gammaHat hG ih))

end GI.Graph
