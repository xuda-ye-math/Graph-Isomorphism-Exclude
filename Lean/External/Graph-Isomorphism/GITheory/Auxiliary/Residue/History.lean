module

public import GITheory.Auxiliary.Common.Span
public import GITheory.Auxiliary.Residue.Reverse

@[expose] public section

/-!
# From complete physical lifts to an internal family

The coefficient algebra lives in the current history. The span proof
uses all physical labels and does not assume a homomorphic section.
-/

noncomputable section

namespace GI.Auxiliary.Common.Regular

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Projection GI.Auxiliary.Residue

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {M : Type*} [Ring M] [Algebra F M] {R : Regular F V M}
variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

def inside (C : Subalgebra F M) (u : Cˣ) : Mˣ := Units.map C.val.toMonoidHom u

def kernelAt (R : Regular F V M) (A : Side F G V) (C : Subalgebra F M) :=
  (R.kernel A).comap C.val

namespace Supports

variable (s : R.Supports A) (C : Subalgebra F M)

include s in
theorem conjugation {g : G} {p : Cˣ} (hp : R.Label A g (inside C p)) :
    Normalizes (R.kernelAt A C) p := by
  constructor
  · intro a ha
    obtain ⟨u,hu⟩ := hp
    exact s.conjugates hu ha
  · intro a ha
    obtain ⟨u,hu⟩ := s.inv hp
    exact s.conjugates hu ha

structure Section where
  choose : G → Cˣ
  correct : ∀ g, R.Label A g (inside C (choose g))

namespace Section

variable {s C} (L : Section (R := R) (A := A) C)

def family (s : R.Supports A) : Family F G C where
  coeff := R.kernelAt A C
  lift g := L.choose g
  normal g := s.conjugation C (L.correct g)
  one := s.kernel_of_label (L.correct 1)
  factor g h := by
    have ht := s.mul (s.mul (L.correct g) (L.correct h)) (s.inv (L.correct (g*h)))
    rw [mul_inv_cancel] at ht
    exact s.kernel_of_label ht

variable [Finite M] [Module.Finite F R.D]

theorem family_iff (s : R.Supports A) (g : G) (p : Cˣ) :
    (L.family s).allows g p ↔ R.Label A g (inside C p) := by
  constructor
  · intro h
    have ht : R.Label A 1 (inside C p * (inside C (L.choose g))⁻¹) :=
      R.label_of_kernel A h
    simpa only [one_mul,inv_mul_cancel_right] using s.mul ht (L.correct g)
  · intro h
    have ht := s.mul h (s.inv (L.correct g))
    rw [mul_inv_cancel] at ht
    exact s.kernel_of_label ht

end Section

variable [Finite M]

theorem spanning (h : s.span C = C) : Spanning (R.kernelAt A C) := by
  let U := Submodule.span F (translates (R.kernelAt A C))
  have h₁ : s.vector C ≤ U.map C.val.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,a,ha,rfl⟩
    obtain ⟨ht,hc⟩ := (s.labels_iff C p).mp hp
    let y := restrictUnit C p.2 hc
    have hn : Normalizes (R.kernelAt A C) y := s.conjugation C ht
    let x : R.kernelAt A C := ⟨⟨a,ha.2⟩,ha.1⟩
    exact ⟨_,Submodule.subset_span ⟨x,y,hn,rfl⟩,rfl⟩
  apply top_unique
  intro x _
  have h₂ : x.val ∈ s.span C := h.ge x.property
  obtain ⟨y,hy,he⟩ := h₁ h₂
  exact (show y = x from Subtype.ext he) ▸ hy

end Supports

end GI.Auxiliary.Common.Regular
