module

public import GITheory.Group.Coset
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

/-!
# Lifting cosets and retaining correlated projections

In G1 a quotient subgroup is represented by its full preimage. Lifted
generators alone need not generate that preimage. The kernel supplies the
missing generators. Diagonal tests always use pairs with a common source.
-/

namespace GI

variable {G H L : Type*} [Group G] [Group H] [Group L]

/-- Project both a representative and its entire source group. -/
theorem project_coset (f : G →* H) (A : Subgroup G) (u : G) :
    f '' RightSet A u = RightSet (A.map f) (f u) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_rightSet, ← map_inv, ← map_mul]
    exact Subgroup.mem_map_of_mem f hx
  · rintro ⟨x, hx, he⟩
    refine ⟨x * u, (mul_mem_rightSet _ _ _).mpr hx, ?_⟩
    rw [map_mul, he, inv_mul_cancel_right]

/-- Any lift of the representative works, independently of a choice of
lifts for the generators. -/
theorem lift_coset (f : G →* H) (A : Subgroup H) (u : G) :
    f ⁻¹' RightSet A (f u) = RightSet (A.comap f) u := by
  ext x
  change f x * (f u)⁻¹ ∈ A ↔ f (x * u⁻¹) ∈ A
  rw [map_mul, map_inv]

theorem lift_coset_inside_image (f : G →* H) (A : Subgroup H) (v : H)
    (h : RightSet A v ⊆ Set.range f) :
    ∃ u, f u = v ∧ A ≤ f.range ∧ f ⁻¹' RightSet A v = RightSet (A.comap f) u := by
  obtain ⟨u, rfl⟩ := h (mem_rightSet_self A v)
  refine ⟨u, rfl, ?_, lift_coset f A u⟩
  intro x hx
  obtain ⟨y, hy⟩ := h ((mul_mem_rightSet x (f u) A).mpr hx)
  exact ⟨y * u⁻¹, by rw [map_mul, map_inv, hy, mul_inv_cancel_right]⟩

/-- The kernel is included before projection back to the quotient. -/
theorem lift_generators (f : G →* H) (A : Subgroup H) (s : Set G)
    (h : Subgroup.closure (f '' s) = A) :
    Subgroup.closure s ⊔ f.ker = A.comap f := by
  rw [← h, ← MonoidHom.map_closure, Subgroup.comap_map_eq]

theorem preimage_inter (f : G →* H) (hf : Function.Surjective f) (S T : Set H) :
    f '' (f ⁻¹' S ∩ f ⁻¹' T) = S ∩ T :=
  Set.image_preimage_eq (S ∩ T) hf

/-- Lift one intersection query on a section to the ambient group, then
recover its exact answer. Here `i` embeds the numerator and `q` is the
quotient map. -/
theorem section_inter (i : L →* G) (hi : Function.Injective i)
    (q : L →* H) (hq : Function.Surjective q) (A B : Subgroup H) (u v : L) :
    q '' (i ⁻¹' (RightSet ((A.comap q).map i) (i u) ∩
      RightSet ((B.comap q).map i) (i v))) =
    RightSet A (q u) ∩ RightSet B (q v) := by
  rw [Set.preimage_inter, lift_coset, lift_coset,
    Subgroup.comap_map_eq_self_of_injective hi, Subgroup.comap_map_eq_self_of_injective hi,
    ← lift_coset, ← lift_coset, preimage_inter q hq]

namespace CosetAnswer

/-- Push a complete answer forward, preserving failure. -/
def project (f : G →* H) : CosetAnswer G → CosetAnswer H
  | none => none
  | some (A, u) => some (A.map f, f u)

theorem solutions_project (f : G →* H) (a : CosetAnswer G) :
    (project f a).solutions = f '' a.solutions := by
  rcases a with _ | ⟨A, u⟩
  · exact (Set.image_empty f).symm
  · exact (project_coset f A u).symm

/-- Lifting requires only a function choosing representatives, with no
homomorphism assumption on that function. -/
def lift (f : G →* H) (r : H → G) : CosetAnswer H → CosetAnswer G
  | none => none
  | some (A, v) => some (A.comap f, r v)

theorem solutions_lift (f : G →* H) (r : H → G) (hr : Function.RightInverse r f)
    (a : CosetAnswer H) : (lift f r a).solutions = f ⁻¹' a.solutions := by
  rcases a with _ | ⟨A, v⟩
  · rfl
  · change RightSet (A.comap f) (r v) = f ⁻¹' RightSet A v
    rw [← lift_coset, hr v]

end CosetAnswer

/-- Equality of the two coordinates is a subgroup constraint. -/
def diagonal (G : Type*) [Group G] : Subgroup (G × G) :=
  (MonoidHom.fst G G).eqLocus (MonoidHom.snd G G)

@[simp] theorem mem_diagonal (p : G × G) : p ∈ diagonal G ↔ p.1 = p.2 := Iff.rfl

/-- Test the common image of both maps. Projecting the input to each
coordinate separately would forget that the preimages have to agree. -/
theorem paired_diagonal (f g : G →* H) (S : Set G) :
    (f.prod g) '' (S ∩ (f.eqLocus g : Set G)) =
      (f.prod g) '' S ∩ (diagonal H : Set (H × H)) :=
  Set.image_inter_preimage (f.prod g) S (diagonal H)

/-- Pull the successful diagonal pairs back *inside* the original set.
All elements of a fiber that were allowed initially are retained. -/
theorem paired_diagonal_pullback (f g : G →* H) (S : Set G) :
    S ∩ (f.prod g) ⁻¹' ((f.prod g) '' S ∩ (diagonal H : Set (H × H))) =
      S ∩ (f.eqLocus g : Set G) := by
  ext x
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨x, h.1, rfl⟩, h.2⟩⟩

/-- For a full preimage in a square, every equal pair has an equal lift.
This is stronger than equality modulo the kernel for a particular lift. -/
theorem lift_diagonal (q : L →* H) (hq : Function.Surjective q) (S : Set (H × H)) :
    q.prodMap q '' ((q.prodMap q) ⁻¹' S ∩ (diagonal L : Set (L × L))) =
      S ∩ (diagonal H : Set (H × H)) := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hs, he⟩, hxy⟩
    rw [← hxy]
    exact ⟨hs, congrArg q (show x = y from he)⟩
  · rintro ⟨hs, he⟩
    change a = b at he
    subst b
    obtain ⟨x, rfl⟩ := hq a
    exact ⟨(x, x), ⟨hs, rfl⟩, rfl⟩

/-- A diagonal query in a section uses one diagonal query in the ambient
square. The coset in the ambient square includes the full denominators. -/
theorem section_diagonal (i : L →* G) (hi : Function.Injective i)
    (q : L →* H) (hq : Function.Surjective q) (A : Subgroup (H × H)) (u : L × L) :
    q.prodMap q '' ((i.prodMap i) ⁻¹'
      (RightSet ((A.comap (q.prodMap q)).map (i.prodMap i)) (i.prodMap i u) ∩
       (diagonal G : Set (G × G)))) =
      RightSet A (q.prodMap q u) ∩ (diagonal H : Set (H × H)) := by
  have hi₂ : Function.Injective (i.prodMap i) := by
    intro x y he
    exact Prod.ext (hi (congrArg Prod.fst he)) (hi (congrArg Prod.snd he))
  have hd : (i.prodMap i) ⁻¹' (diagonal G : Set (G × G)) = (diagonal L : Set (L × L)) := by
    ext p
    exact hi.eq_iff
  rw [Set.preimage_inter, hd, lift_coset, Subgroup.comap_map_eq_self_of_injective hi₂,
    ← lift_coset, lift_diagonal q hq]

end GI
