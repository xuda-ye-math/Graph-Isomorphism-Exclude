module

public import GITheory.Graph.Lift

@[expose] public section

/-!
# The three string stabilizations

The first uses ordered pairs of flags. After taking the image on old
vertices and endpoint classes, the second uses new vertices and the third
uses ordered pairs of new vertices. All three actions use the right-action
adapter, while the displayed vertex maps are forward permutations.
-/

noncomputable section

namespace GI.Graph

section Strings

variable {A X : Type*} [Group A] (π : A →* Equiv.Perm X)

def bit (P : Prop) : ℕ := by
  classical
  exact if P then 1 else 0

theorem bit_eq_iff (P Q : Prop) : bit P = bit Q ↔ (P ↔ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [bit, hP, hQ]

def orderedPairs : RightAction A (X × X) :=
  (RightAction.ofPerm π).prod (RightAction.ofPerm π)

theorem mem_point_string (c : X → ℕ) (g : A) :
    g ∈ (RightAction.ofPerm π).colorStabilizer c ↔ ∀ x, c (π g x) = c x := by
  constructor
  · intro h x
    simpa using h (π g x)
  · intro h x
    simpa using h ((π g)⁻¹ x)

theorem mem_pair_string (r : X → X → Prop) (g : A) :
    g ∈ (orderedPairs π).colorStabilizer (fun p => bit (r p.1 p.2)) ↔
      ∀ x y, r (π g x) (π g y) ↔ r x y := by
  constructor
  · intro h x y
    have he : bit (r (π g x) (π g y)) = bit (r ((π g)⁻¹ (π g x)) ((π g)⁻¹ (π g y))) :=
      h (π g x, π g y)
    simpa [bit_eq_iff] using he
  · rintro h ⟨x, y⟩
    exact (bit_eq_iff _ _).mpr (by simpa [orderedPairs] using h ((π g)⁻¹ x) ((π g)⁻¹ y))

end Strings

variable {V : Type*} {G : SimpleGraph V} {R : Set V} {k : ℕ}
  (K : Subgroup (Equiv.Perm (explored G R k)))

abbrev VertexPair (G : SimpleGraph V) (R : Set V) (k : ℕ) :=
  Equiv.Perm (explored G R k) × Equiv.Perm (frontier G R k)

def endpointString (p : Flag G R k × Flag G R k) : ℕ :=
  bit (endpoint p.1 = endpoint p.2)

/-- First filter. -/
def equalGroup : Subgroup (liftGroup K) :=
  (orderedPairs (flags K)).colorStabilizer endpointString

theorem mem_equalGroup (g : liftGroup K) :
    g ∈ equalGroup K ↔ RespectsEndpoints (flags K g) :=
  mem_pair_string (flags K) (fun f t => endpoint f = endpoint t) g

/-- The homomorphism to permutations of the endpoint classes. -/
def classAction : equalGroup K →* Equiv.Perm (frontier G R k) where
  toFun g := endpointPerm (flags K g.val) ((mem_equalGroup K _).mp g.property)
  map_one' := by
    symm
    apply endpointPerm_unique
    intro f
    change endpoint f = endpoint (flags K 1 f)
    rw [map_one]
    rfl
  map_mul' g h := by
    symm
    apply endpointPerm_unique
    intro f
    rw [Equiv.Perm.mul_apply, endpointPerm_apply, endpointPerm_apply]
    change endpoint (flags K g.val (flags K h.val f)) = endpoint (flags K (g.val * h.val) f)
    rw [map_mul]
    rfl

@[simp] theorem classAction_apply (g : equalGroup K) (f : Flag G R k) :
    classAction K g (endpoint f) = endpoint (flags K g.val f) :=
  endpointPerm_apply _ ((mem_equalGroup K _).mp g.property) _

/-- Retain the old vertex action when passing to the image. -/
def pairHom : equalGroup K →* VertexPair G R k :=
  (K.subtype.comp ((base K).comp (equalGroup K).subtype)).prod (classAction K)

def pairGroup : Subgroup (VertexPair G R k) := (pairHom K).range

theorem mem_pairGroup (p : VertexPair G R k) :
    p ∈ pairGroup K ↔ p.1 ∈ K ∧ Incidence p.1 p.2 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(base K g.val).property, incidence_of_flags _ _ (flags K g.val)
      (origin_flags g.val) (fun f => (classAction_apply K g f).symm)⟩
  · rintro ⟨hp, hi⟩
    let g : liftGroup K := ⟨(⟨p.1, hp⟩, mapFlags p.1 p.2 hi), fun _ => rfl⟩
    let h : equalGroup K := ⟨g, (mem_equalGroup K g).mpr (respects_mapFlags _ _ hi)⟩
    refine ⟨h, Prod.ext rfl ?_⟩
    exact (endpointPerm_unique _ ((mem_equalGroup K _).mp h.property) p.2 (fun _ => rfl)).symm

def newAction : pairGroup K →* Equiv.Perm (frontier G R k) :=
  (MonoidHom.snd _ _).comp (pairGroup K).subtype

def vertexString (y : frontier G R k) : ℕ := color G y.val

/-- Second filter. -/
def colorGroup : Subgroup (pairGroup K) :=
  (RightAction.ofPerm (newAction K)).colorStabilizer vertexString

theorem mem_colorGroup (g : pairGroup K) :
    g ∈ colorGroup K ↔ ∀ y, color G (g.val.2 y).val = color G y.val :=
  mem_point_string (newAction K) vertexString g

def lastAction : colorGroup K →* Equiv.Perm (frontier G R k) :=
  (newAction K).comp (colorGroup K).subtype

def edgeString (p : (frontier G R k) × (frontier G R k)) : ℕ :=
  bit (G.Adj p.1.val p.2.val)

/-- Third filter. -/
def edgeGroup : Subgroup (colorGroup K) :=
  (orderedPairs (lastAction K)).colorStabilizer edgeString

theorem mem_edgeGroup (g : colorGroup K) :
    g ∈ edgeGroup K ↔ ∀ y z, G.Adj (g.val.val.2 y).val (g.val.val.2 z).val ↔
      G.Adj y.val z.val :=
  mem_pair_string (lastAction K) (fun y z => G.Adj y.val z.val) g

def filteredHom : edgeGroup K →* VertexPair G R k :=
  (pairGroup K).subtype.comp ((colorGroup K).subtype.comp (edgeGroup K).subtype)

theorem mem_filtered (p : VertexPair G R k) :
    p ∈ (filteredHom K).range ↔
      p.1 ∈ K ∧ Incidence p.1 p.2 ∧
      (∀ y, color G (p.2 y).val = color G y.val) ∧
      (∀ y z, G.Adj (p.2 y).val (p.2 z).val ↔ G.Adj y.val z.val) := by
  constructor
  · rintro ⟨g, rfl⟩
    have h := (mem_pairGroup K _).mp g.val.val.property
    exact ⟨h.1, h.2, (mem_colorGroup K _).mp g.val.property, (mem_edgeGroup K _).mp g.property⟩
  · rintro ⟨hp, hi, hc, he⟩
    let u : pairGroup K := ⟨p, (mem_pairGroup K p).mpr ⟨hp, hi⟩⟩
    let v : colorGroup K := ⟨u, (mem_colorGroup K u).mpr hc⟩
    exact ⟨⟨v, (mem_edgeGroup K v).mpr he⟩, rfl⟩

theorem pair_gammaHat {d : ℕ} (h : GammaHat d (liftGroup K)) :
    GammaHat d (pairGroup K) :=
  GammaHat.of_surjective (pairHom K).rangeRestrict (pairHom K).rangeRestrict_surjective
    (h.subgroup (equalGroup K))

theorem edge_gammaHat {d : ℕ} (h : GammaHat d (liftGroup K)) :
    GammaHat d (edgeGroup K) :=
  ((pair_gammaHat K h).subgroup (colorGroup K)).subgroup (edgeGroup K)

end GI.Graph
