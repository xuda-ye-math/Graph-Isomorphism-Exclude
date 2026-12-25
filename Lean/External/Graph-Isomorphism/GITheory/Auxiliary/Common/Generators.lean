module

public import GITheory.Auxiliary.Common.Full

@[expose] public section

/-!
# Computing a span algebra without enumerating labels

One unit over each generator suffices, even when the permutation
representation has a kernel. Any other lift differs by an allowed
unit of the full kernel algebra.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)

namespace Supports

variable {R A} (s : R.Supports A)
variable [Finite M] (C : Subalgebra F M)

structure Lifts where
  pairs : List (G × Mˣ)
  valid : ∀ t ∈ pairs, t ∈ s.labels C
  full : listGroup (pairs.map (MonoidHom.fst G Mˣ)) = ⊤

namespace Lifts

variable {s C} (l : s.Lifts C)

theorem le : listGroup l.pairs ≤ s.labels C :=
  (Subgroup.closure_le _).mpr (fun _ ht => l.valid _ ht)

theorem surjective (g : G) : ∃ p : Mˣ, (g,p) ∈ listGroup l.pairs := by
  have hf : (listGroup l.pairs).map (MonoidHom.fst G Mˣ) = ⊤ := by
    rw [← listGroup_map,l.full]
  have hm : g ∈ (listGroup l.pairs).map (MonoidHom.fst G Mˣ) := hf.symm ▸ Subgroup.mem_top _
  obtain ⟨⟨h,p⟩,hp,rfl⟩ := hm
  exact ⟨p,hp⟩

def rows : List M := l.pairs.map fun p => p.2.val

def atoms : Set M := ↑(R.kernel A ⊓ C) ∪ {a | a ∈ l.rows}

theorem subset : l.atoms ⊆ s.span C := by
  rintro a (ha|ha)
  · exact s.coeff C ha
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    have hm := (s.labels_iff _ _).mp (l.valid _ ht)
    exact s.unit C hm.1 hm.2

variable {D : Subalgebra F M}

def contained (D : Subalgebra F M) (G : Type*) [Group G] : Subgroup (G × Mˣ) where
  carrier := {t | t.2.val ∈ D}
  one_mem' := D.one_mem
  mul_mem' := fun ha hb => D.mul_mem ha hb
  inv_mem' := fun ha => inverse_mem D ha

theorem unit_mem (hd : l.atoms ⊆ D) {t : G × Mˣ} (ht : t ∈ s.labels C) :
    t.2.val ∈ D := by
  have h : listGroup l.pairs ≤ contained D G :=
    (Subgroup.closure_le _).mpr fun p hp => hd (Or.inr (List.mem_map.mpr ⟨p,hp,rfl⟩))
  obtain ⟨q,hq⟩ := l.surjective t.1
  have hu := (s.labels C).mul_mem ht ((s.labels C).inv_mem (l.le hq))
  have hm := (s.labels_iff C _).mp hu
  rw [Prod.fst_mul,Prod.fst_inv,Prod.snd_mul,Prod.snd_inv,mul_inv_cancel] at hm
  have hk : (t.2*q⁻¹).val ∈ D := hd (Or.inl ⟨s.kernel_of_label hm.1,hm.2⟩)
  have he := D.mul_mem hk (show q.val ∈ D from h hq)
  rwa [← Units.val_mul,inv_mul_cancel_right] at he

theorem generate (hd : l.atoms ⊆ D) : s.span C ≤ D := by
  change s.vector C ≤ D.toSubmodule
  apply Submodule.span_le.mpr
  rintro z ⟨p,hp,a,ha,rfl⟩
  exact D.mul_mem (hd (Or.inl ha)) (l.unit_mem hd hp)

theorem generated : Algebra.adjoin F l.atoms = s.span C :=
  le_antisymm (Algebra.adjoin_le l.subset) (l.generate Algebra.subset_adjoin)

end Lifts
end Supports

end Regular

end GI.Auxiliary.Common
