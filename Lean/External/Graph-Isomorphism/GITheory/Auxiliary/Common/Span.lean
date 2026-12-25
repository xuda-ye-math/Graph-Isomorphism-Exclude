module

public import GITheory.Auxiliary.Common.Normalize

@[expose] public section

/-!
# The linear span at one history

Generate the span by all left translates of the allowed unit images
by arbitrary elements of the kernel algebra. Normalization makes this
linear span itself a unital algebra.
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
variable (C : Subalgebra F M) [Finite M]

def products : Set M :=
  {z | ∃ (t : G × Mˣ), t ∈ s.labels C ∧ ∃ a ∈ R.kernel A ⊓ C, a*t.2.val = z}

theorem one : 1 ∈ s.products C :=
  ⟨1,(s.labels C).one_mem,1,(R.kernel A ⊓ C).one_mem,mul_one _⟩

theorem multiply_closed {x y : M} (hx : x ∈ s.products C) (hy : y ∈ s.products C) :
    x*y ∈ s.products C := by
  obtain ⟨p,hp,a,ha,rfl⟩ := hx
  obtain ⟨q,hq,b,hb,rfl⟩ := hy
  have ht := s.normalizes ((s.labels_iff C _).mp hp).1 ((s.labels_iff C _).mp hp).2 hb
  refine ⟨p*q,(s.labels C).mul_mem hp hq,_,(R.kernel A ⊓ C).mul_mem ha ht,?_⟩
  rw [Prod.snd_mul,Units.val_mul]
  simp only [mul_assoc,Units.inv_mul_cancel_left]

def vector := Submodule.span F (s.products C)

theorem closed : s.vector C * s.vector C ≤ s.vector C := by
  unfold vector
  rw [Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro z ⟨x,hx,y,hy,rfl⟩
  exact Submodule.subset_span (s.multiply_closed C hx hy)

def span : Subalgebra F M :=
  (s.vector C).toSubalgebra (Submodule.subset_span (s.one C))
    (fun _ _ hp hq => s.closed C (Submodule.mul_mem_mul hp hq))

theorem subset : s.products C ⊆ s.span C := Submodule.subset_span

theorem span_le : s.span C ≤ C := by
  change s.vector C ≤ C.toSubmodule
  apply Submodule.span_le.mpr
  rintro z ⟨p,hp,a,ha,rfl⟩
  exact C.mul_mem ha.2 ((s.labels_iff _ _).mp hp).2

theorem coeff : R.kernel A ⊓ C ≤ s.span C := by
  intro a ha
  exact s.subset C ⟨1,(s.labels C).one_mem,a,ha,mul_one _⟩

theorem unit {p : Mˣ} {g : G} (hp : R.Label A g p) (hc : p.val ∈ C) :
    p.val ∈ s.span C :=
  s.subset C ⟨(g,p),⟨hp,hc⟩,1,(R.kernel A ⊓ C).one_mem,one_mul _⟩

end Supports

end Regular

end GI.Auxiliary.Common
