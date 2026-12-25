module

public import GIReduce.Auxiliary.Residue.Sections
public import GIReduce.Auxiliary.Residue.First
public import GIReduce.Auxiliary.Common.Quotient

@[expose] public section

/-!
# Exact and necessary tests for the recorded pairs

Every physical solution gives specified compatible lifts. Keeping the
pointwise statement permits a restart using the actual first unit.
-/

noncomputable section

namespace GI.Auxiliary.Common.Regular

open GI.Position.Batches Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Projection GI.Auxiliary.Residue

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {M : Type*} [Ring M] [Algebra F M] {R : Regular F V M}
variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {n t : ℕ} {f : R.Endpoint A n t} {g : R.flip.Endpoint B n t} {T : Set (G × H)}
    [Finite M] {C : Subalgebra F M}

namespace Record

variable (z : Record f g T C)

def unit := restrictUnit C z.target z.inside

variable [Finite (RowEnd F V)] [DecidableEq F]
variable {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)

theorem pair {i : G} {j : H} {a b : Mˣ}
    (ha : R.Label A i a) (hb : R.flip.Label B j (turn b))
    (hc : a.val ∈ C) (hd : b.val ∈ C) (he : b*a = z.target) :
    let x := restrictUnit C a hc
    let y := (restrictUnit C b hd)⁻¹
    (z.source d).allows i x ∧ (z.opposite d).allows j y ∧ x = y*z.unit := by
  intro x y
  rw [z.source_iff,z.opposite_iff]
  refine ⟨ha,?_,?_⟩
  · unfold y
    rw [inv_inv]
    exact hb
  · rw [eq_inv_mul_iff_mul_eq]
    exact Units.ext (Subtype.ext (congrArg Units.val he))

theorem translates (i : G × H) :
    i ∈ T ↔ (z.source d).equation (z.opposite d) z.unit i := by
  conv_lhs => rw [z.exact]
  constructor
  · rintro ⟨a,b,ha,hb,hc,hd,he⟩
    obtain ⟨h,h',e⟩ := z.pair d ha hb hc hd he
    refine ⟨_,h,?_⟩
    rwa [e,mul_inv_cancel_right]
  · rintro ⟨x,hx,hy⟩
    rw [z.source_iff] at hx
    rw [z.opposite_iff] at hy
    refine ⟨_,_,hx,hy,x.val.property,?_,?_⟩
    · exact (show _ ∈ C from ((x*z.unit⁻¹)⁻¹).val.property)
    · change Regular.inside C ((x*z.unit⁻¹)⁻¹*x) = _
      rw [mul_inv_rev,inv_inv,inv_mul_cancel_right]
      rfl

variable {W : Type*} [Ring W] [Algebra F W] (π : C →ₐ[F] W) {l : ℕ}

theorem obstacle (o : ((z.source d).map π).Obstacle ((z.opposite d).map π)
    (Units.map π.toMonoidHom z.unit) l) :
    z.Necessary π (rowSpan F o.left) (rowSpan F o.right) := by
  intro i j a b ha hb hc hd he
  obtain ⟨h,h',e⟩ := z.pair d ha hb hc hd he
  exact o.required (i,j) _ _ ((z.source d).preserves π h) ((z.opposite d).preserves π h')
    (by rw [e,← map_mul]; rfl)

end Record

end GI.Auxiliary.Common.Regular
