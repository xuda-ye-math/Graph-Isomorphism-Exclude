module

public import GITheory.Auxiliary.SingleExponential.Components.Conjugate

@[expose] public section

/-!
# Movement and ratios on projected algebras

An actual solution transports the entire linear relation by conjugation.
The ratio of two solutions over one label belongs to this relation and
gives precisely the ratio of the corrections in each corner.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Endpoints

open GI.Auxiliary.Residue

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {z w : Address P R}
    {g : G} {p r q t : Wˣ}

theorem normal_left (e : (motion P R).act z g = w)
    (h : Pass P R (cut P R z x) (cut P R w y) g p r) (b : Corner w.1) :
    b ∈ left P R y w ↔ R.bring (first e) h.left b ∈ left P R x z := by
  rw [mem_left,mem_left]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨_,(transport e h b a).mpr ha⟩
  · rintro ⟨a,ha⟩
    obtain ⟨a',rfl⟩ := P.bring_surjective (second e) h.right a
    exact ⟨_,(transport e h b a').mp ha⟩

theorem normal_right (e : (motion P R).act z g = w)
    (h : Pass P R (cut P R z x) (cut P R w y) g p r) (a : Corner w.2) :
    a ∈ right P R y w ↔ P.bring (second e) h.right a ∈ right P R x z := by
  rw [mem_right,mem_right]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨_,(transport e h b a).mpr hb⟩
  · rintro ⟨b,hb⟩
    obtain ⟨b',rfl⟩ := R.bring_surjective (first e) h.left b
    exact ⟨_,(transport e h b' a).mp hb⟩

theorem left_top_iff (e : (motion P R).act z g = w)
    (h : Pass P R (cut P R z x) (cut P R w y) g p r) :
    left P R y w = ⊤ ↔ left P R x z = ⊤ := by
  constructor
  · intro u
    refine top_unique fun b _ => ?_
    obtain ⟨b',rfl⟩ := R.bring_surjective (first e) h.left b
    exact (normal_left e h b').mp (by rw [u]; trivial)
  · intro u
    exact top_unique fun b _ => (normal_left e h b).mpr (by rw [u]; trivial)

theorem right_top_iff (e : (motion P R).act z g = w)
    (h : Pass P R (cut P R z x) (cut P R w y) g p r) :
    right P R y w = ⊤ ↔ right P R x z = ⊤ := by
  constructor
  · intro u
    refine top_unique fun a _ => ?_
    obtain ⟨a',rfl⟩ := P.bring_surjective (second e) h.right a
    exact (normal_right e h a').mp (by rw [u]; trivial)
  · intro u
    exact top_unique fun a _ => (normal_right e h a).mpr (by rw [u]; trivial)

theorem ratio (h : Pass P R (cut P R z x) y g p r)
    (k : Pass P R (cut P R z x) y g q t) :
    (R.correction z.1 h.left * (R.correction z.1 k.left)⁻¹).val ∈ left P R x z ∧
    (P.correction z.2 h.right * (P.correction z.2 k.right)⁻¹).val ∈ right P R x z := by
  rw [R.correction_ratio,P.correction_ratio]
  let d : R.coeff × P.coeff :=
    (⟨_,(R.quotient h.left k.left).1⟩,⟨_,(P.quotient h.right k.right).1⟩)
  have hd : d ∈ coupled P R x z := (h.mul k.inv).eq.symm
  exact ⟨⟨d,hd,rfl⟩,⟨d,hd,rfl⟩⟩

end GI.Auxiliary.SingleExponential.Components.Endpoints
