module

public import GIE.Descent.Parents

@[expose] public section

/-! # A tuple family and its stabilizer in the current label group -/

noncomputable section
namespace GIE.Descent

open GI GIE.Labels GI.FiniteAlgebra.Transport Equiv
open GIE.Records (Weighted)

variable {b : ℕ} {R J : Subgroup (Map b)} {f g : Map b}
  {X Y Z : List (Row b)}

open GIE.Tuples (Tuple rename)

def relabel {k u v : ℕ} (p : Fin u → Fin v) (x : Tuple k u) : Tuple k v :=
  ⟨x.val.map p,by simpa using x.property⟩

theorem relabel_comp {k u v w : ℕ} (p : Fin u → Fin v) (q : Fin v → Fin w)
    (x : Tuple k u) : relabel q (relabel p x) = relabel (q ∘ p) x :=
  Subtype.ext (List.map_map ..)

theorem relabel_inj {k u v : ℕ} {p : Fin u → Fin v} (h : Function.Injective p) :
    Function.Injective (relabel (k := k) p) := by
  intro x y e
  exact Subtype.ext (List.map_injective_iff.mpr h (congrArg Subtype.val e))

structure Stamp (R : Subgroup (Map b)) where
  u : ℕ
  k : ℕ
  ρ : R →* Perm (Fin u)
  Z : List (Tuple k u)

namespace Stamp

variable (s : Stamp R)

def shift (x : R) (M : Finset (Tuple s.k s.u)) :=
  M.map (rename (s.ρ x)⁻¹).toEmbedding

theorem shift_one (M : Finset (Tuple s.k s.u)) : s.shift 1 M = M := by
  have h : (rename (k := s.k) (s.ρ 1)⁻¹).toEmbedding = Function.Embedding.refl _ := by
    apply Function.Embedding.ext
    intro x
    apply Subtype.ext
    simp [rename]
  rw [shift,h,Finset.map_refl]

theorem shift_mul (x y : R) (M : Finset (Tuple s.k s.u)) :
    s.shift (x*y) M = s.shift y (s.shift x M) := by
  rw [shift,shift,shift,Finset.map_map]
  congr 1
  apply Function.Embedding.ext
  intro a
  change rename (s.ρ (x*y))⁻¹ a = rename (s.ρ y)⁻¹ (rename (s.ρ x)⁻¹ a)
  apply Subtype.ext
  simp [rename, Function.comp_def]

def fixes : Subgroup (Map b) where
  carrier := {g | ∃ x : R, x.val = g ∧ s.shift x s.Z.toFinset = s.Z.toFinset}
  one_mem' := ⟨1,rfl,s.shift_one _⟩
  mul_mem' := by
    rintro _ _ ⟨x,rfl,h⟩ ⟨y,rfl,v⟩
    exact ⟨x*y,rfl,by rw [shift_mul,h,v]⟩
  inv_mem' := by
    rintro _ ⟨x,rfl,h⟩
    refine ⟨x⁻¹,rfl,?_⟩
    conv => lhs; rhs; rw [← h]
    rw [← shift_mul,mul_inv_cancel,shift_one]

theorem le : s.fixes ≤ R := by
  rintro _ ⟨x,rfl,_⟩
  exact x.property

theorem mem (x : R) : x.val ∈ s.fixes ↔ s.shift x s.Z.toFinset = s.Z.toFinset := by
  constructor
  · rintro ⟨y,e,h⟩
    rwa [← show y = x from Subtype.ext e]
  · exact fun h => ⟨x,rfl,h⟩

theorem same (x y : R) :
    s.shift x s.Z.toFinset = s.shift y s.Z.toFinset ↔ x.val * y.val⁻¹ ∈ s.fixes := by
  rw [show x.val * y.val⁻¹ = (x*y⁻¹).val from rfl,mem,shift_mul]
  constructor
  · intro h
    rw [h,← shift_mul,mul_inv_cancel,shift_one]
  · intro h
    have p := congrArg (s.shift y) h
    rwa [← shift_mul,inv_mul_cancel,shift_one] at p

end Stamp

end GIE.Descent
