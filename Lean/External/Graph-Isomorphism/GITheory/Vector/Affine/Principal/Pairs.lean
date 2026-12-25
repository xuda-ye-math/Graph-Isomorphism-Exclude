module
public import Mathlib.Algebra.Module.Torsion.Field

public import GITheory.Group.Simple.Alternating.Pair
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

/-!
# A characteristic-free bound for alternating actions

Use a noncommuting pair on each of several disjoint five-letter sets.
Applying one commutator map isolates a single coefficient of any
linear dependence among their first operators. This also applies to
the genuine conjugation action attached to a projective representation.
-/

namespace GI.Vector.Affine.Slots

open Module Equiv

theorem independent {ι R : Type*} [Fintype ι] [Ring R] (F : Type*) [Field F] [Algebra F R]
    (a b : ι → R) (hn : ∀ i, a i * b i ≠ b i * a i)
    (hc : ∀ i j, i ≠ j → a i * b j = b j * a i) :
    LinearIndependent F a := by
  apply Fintype.linearIndependent_iff.mpr
  intro c he i
  have h : (∑ j, c j • (a j * b i - b i * a j)) = 0 := by
    simp only [smul_sub,← Algebra.smul_mul_assoc _ _ (b i),← mul_smul_comm _ (b i),Finset.sum_sub_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,he,zero_mul,mul_zero,sub_self]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at h
  · exact (smul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (hn i))
  · intro j _ hj
    rw [hc j i hj,sub_self,smul_zero]

variable {n : ℕ}

theorem pairs (n : ℕ) :
    ∃ a b : Fin (n/5) → alternatingGroup (Fin n),
      (∀ i, a i * b i ≠ b i * a i) ∧
      (∀ i j, i ≠ j → a i * b j = b j * a i) := by
  obtain ⟨g,h,hg,hh,hne,_⟩ := Alternating.exists_perfect_pair
    (X := Fin 5) (by rw [Nat.card_fin])
  let t (i : Fin (n/5)) : Fin 5 ↪ Fin n :=
    ⟨fun j => ⟨5*i.val+j.val,by omega⟩,fun j k he => Fin.ext (by
      have ht := congrArg Fin.val he
      dsimp at ht
      omega)⟩
  let a (i : Fin (n/5)) : alternatingGroup (Fin n) :=
    ⟨_,(Alternating.embedded_threeCycle (t i) hg).mem_alternatingGroup⟩
  let b (i : Fin (n/5)) : alternatingGroup (Fin n) :=
    ⟨_,(Alternating.embedded_threeCycle (t i) hh).mem_alternatingGroup⟩
  refine ⟨a,b,?_,?_⟩
  · intro i he
    apply hne
    apply Subtype.ext
    apply Perm.viaEmbeddingHom_injective (t i)
    rw [Subgroup.coe_mul,Subgroup.coe_mul,map_mul,map_mul]
    exact congrArg Subtype.val he
  · intro i j hij
    apply Subtype.ext
    apply Perm.Disjoint.commute
    rw [Perm.disjoint_iff_disjoint_support,Finset.disjoint_left]
    change ∀ ⦃x⦄, x ∈ (Perm.viaEmbeddingHom (t i) g.val).support →
      x ∉ (Perm.viaEmbeddingHom (t j) h.val).support
    rw [Alternating.embedded_support,Alternating.embedded_support]
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,_,he⟩ := Finset.mem_map.mp hy
    have hv := congrArg Fin.val he
    change 5*j.val+v.val = 5*i.val+u.val at hv
    exact hij (Fin.ext (by omega))

theorem alternating_le {R : Type*} [Ring R] (F : Type*) [Field F] [Algebra F R]
    [Module.Finite F R] (f : alternatingGroup (Fin n) →* R)
    (hf : Function.Injective f) : n / 5 ≤ finrank F R := by
  obtain ⟨a,b,hn,hc⟩ := pairs n
  have hi := independent F (fun i => f (a i)) (fun i => f (b i))
    (fun i => by rw [← map_mul,← map_mul]; exact hf.ne (hn i))
    (fun i j hij => by rw [← map_mul,← map_mul,hc i j hij])
  simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank

end GI.Vector.Affine.Slots
