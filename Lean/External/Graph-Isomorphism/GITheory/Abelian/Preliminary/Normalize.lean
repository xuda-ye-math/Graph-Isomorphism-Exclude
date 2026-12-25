module

public import GITheory.Abelian.Preliminary.Input

@[expose] public section

/-!
# Restricting both sources to a common top

A successful top coset fixes a subgroup and one representative on
each side. Pull its subgroup back into the two sources and translate
by the inverse of the first representative. The local kernels survive
unchanged, including when the common top has several row orbits.
-/

namespace GI.Abelian.Preliminary

variable {G Q I : Type*} [Group G] [Group Q] {K : I → Type*} [∀ i, Group (K i)]
  {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
  {A B : Subgroup G} {P : Subgroup Q} {a b z : G}

def restrictTop (π : G →* Q) (A : Subgroup G) (P : Subgroup Q) : Subgroup G :=
  A ⊓ P.comap π

theorem restrict_kernel (x : π.ker) : x.val ∈ restrictTop π A P ↔ x.val ∈ A :=
  ⟨fun h => h.1,fun h => ⟨h,π.ker_le_comap _ x.property⟩⟩

theorem Covers.restrict (h : Covers π e A) (P : Subgroup Q) :
    Covers π e (restrictTop π A P) := by
  intro i u
  obtain ⟨x,hx,he⟩ := h i u
  exact ⟨x,(restrict_kernel x).mpr hx,he⟩

theorem Independent.restrict (h : Independent π e B) (P : Subgroup Q) :
    Independent π e (restrictTop π B P) := by
  intro x hx
  apply (restrict_kernel x).mpr
  apply h
  intro i
  obtain ⟨y,hy,he⟩ := hx i
  exact ⟨y,hy.1,he⟩

theorem restrict_map (h : P ≤ A.map π) : (restrictTop π A P).map π = P := by
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact hg.2
  intro hx
  obtain ⟨g,hg,rfl⟩ := h hx
  exact ⟨g,⟨hg,hx⟩,rfl⟩

def topTarget (π : G →* Q) (A B : Subgroup G) (z : G) :=
  (↑(A.map π) : Set Q) ∩ π '' RightSet B z

structure Normalization (π : G →* Q) (A B : Subgroup G) (z a b : G) (P : Subgroup Q) : Prop where
  left : a ∈ A
  right : b ∈ RightSet B z
  same : π a = π b
  target : RightSet P (π a) = topTarget π A B z

namespace Normalization

variable (h : Normalization π A B z a b P)
include h

theorem limits : P ≤ A.map π ∧ P ≤ B.map π := by
  have hsub (x : Q) (hx : x ∈ P) := h.target.le ((mul_mem_rightSet x _ _).mpr hx)
  constructor
  · exact fun x hx => ((A.map π).mul_mem_cancel_right ⟨a,h.left,rfl⟩).mp (hsub x hx).1
  intro x hx
  have he := (hsub x hx).2
  rw [rightSet_eq_of_mem h.right,project_coset,h.same] at he
  exact (mul_mem_rightSet _ _ _).mp he

theorem direct (ha : Covers π e A) (hb : Independent π e B) :
    Direct π e (restrictTop π A P) (restrictTop π B P) (b * a⁻¹) :=
  ⟨ha.restrict P,hb.restrict P,(restrict_map h.limits.1).trans (restrict_map h.limits.2).symm,
    by rw [map_mul,map_inv,h.same,mul_inv_cancel]⟩

theorem translate (g : G) :
    g ∈ (↑(restrictTop π A P) : Set G) ∩ RightSet (restrictTop π B P) (b * a⁻¹) ↔
      g*a ∈ (↑A : Set G) ∩ RightSet B z := by
  rw [rightSet_eq_of_mem h.right]
  constructor
  · rintro ⟨hg,hg'⟩
    rw [mem_rightSet,mul_inv_rev,inv_inv,← mul_assoc] at hg'
    exact ⟨A.mul_mem hg.1 h.left,hg'.1⟩
  rintro ⟨ha,hb⟩
  have ht : π (g*a) ∈ RightSet P (π a) := h.target.ge
    ⟨⟨g*a,ha,rfl⟩,g*a,(rightSet_eq_of_mem h.right).ge hb,rfl⟩
  rw [map_mul,mul_mem_rightSet] at ht
  refine ⟨⟨(A.mul_mem_cancel_right h.left).mp ha,ht⟩,?_⟩
  rw [mem_rightSet,mul_inv_rev,inv_inv,← mul_assoc]
  refine ⟨hb,?_⟩
  change π (g*a*b⁻¹) ∈ P
  rw [map_mul,map_mul,map_inv,h.same,mul_inv_cancel_right]
  exact ht

theorem restore :
    (fun g => g*a) '' ((↑(restrictTop π A P) : Set G) ∩
      RightSet (restrictTop π B P) (b * a⁻¹)) = (↑A : Set G) ∩ RightSet B z := by
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact (h.translate g).mp hg
  intro hx
  exact ⟨x*a⁻¹,(h.translate _).mpr (by rwa [inv_mul_cancel_right]),inv_mul_cancel_right _ _⟩

end Normalization

theorem no_common_top (h : topTarget π A B z = ∅) :
    (↑A : Set G) ∩ RightSet B z = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro g hg
  have he : π g ∈ topTarget π A B z := ⟨⟨g,hg.1,rfl⟩,g,hg.2,rfl⟩
  rw [h] at he
  exact he

end GI.Abelian.Preliminary
