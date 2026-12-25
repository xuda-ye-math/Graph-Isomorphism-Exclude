module

public import GITheory.Auxiliary.SingleExponential.Operators.Opposite
public import GITheory.Auxiliary.Projection.Closure

@[expose] public section

/-!
# Omitting a normal subgroup of labels

If the subgroup acts linearly, its action matrices can be adjoined
to one coefficient algebra. Normality makes the resulting cyclic
spaces equivariant even for the other, semilinear labels.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C V : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
variable {B : Coefficients K G C} (P : Anchor B V)
open GI.Auxiliary.Projection

namespace Semi

variable {σ : G →* K ≃+* K} (ρ : Semi σ V) {H : Subgroup G} (h : H ≤ σ.ker)

def rows : H →* RowEnd K V where
  toFun a := op ((ρ.linear H.subtype (fun g => h g.property)).act a)
  map_one' := row_ext ρ.act_one
  map_mul' a b := row_ext (ρ.act_mul a b)

@[simp] theorem rows_apply (a : H) (x : V) :
    (ρ.rows h a).unop x = ρ.act a x := rfl

theorem rows_commute {J : Subgroup G} (j : J ≤ σ.ker) {a : H} {b : J}
    (e : a.val * b.val = b.val * a.val) :
    ρ.rows h a * ρ.rows j b = ρ.rows j b * ρ.rows h a := by
  apply row_ext
  intro x
  rw [row_mul,row_mul,rows_apply,rows_apply,rows_apply,rows_apply,← ρ.act_mul,← ρ.act_mul,e]

end Semi

namespace Anchor

variable {H J : Subgroup G} (h : H ≤ B.σ.ker) (j : J ≤ B.σ.ker)

def omitted : Subalgebra K (RowEnd K V) :=
  Algebra.adjoin K (Set.range P.pre ∪ Set.range (P.ρ.rows h))

theorem pre_mem (a : Cᵐᵒᵖ) : P.pre a ∈ P.omitted h :=
  Algebra.subset_adjoin (Or.inl ⟨a,rfl⟩)

theorem rows_mem (a : H) : P.ρ.rows h a ∈ P.omitted h :=
  Algebra.subset_adjoin (Or.inr ⟨a,rfl⟩)

theorem rows_post (a : H) (b : C) : P.post b * P.ρ.rows h a = P.ρ.rows h a * P.post b := by
  apply row_ext
  intro x
  rw [row_mul,row_mul,Semi.rows_apply,Semi.rows_apply,P.move_post,
    B.entrywise _ (h (H.inv_mem a.property))]
  rfl

theorem centralizes {f : RowEnd K V}
    (left : ∀ b, f * P.pre b = P.pre b * f)
    (labels : ∀ a, f * P.ρ.rows h a = P.ρ.rows h a * f) :
    ∀ b ∈ P.omitted h, f * b = b * f := by
  have le : P.omitted h ≤ Subalgebra.centralizer K {f} := by
    apply Algebra.adjoin_le
    intro b hb
    refine (Subalgebra.mem_centralizer_iff _).mpr ?_
    rintro _ (rfl : _ = f)
    rcases hb with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · exact left a
    exact labels a
  exact fun _ hb => (Subalgebra.mem_centralizer_iff _).mp (le hb) f rfl

theorem post_omitted (a : C) : ∀ b ∈ P.omitted h, P.post a * b = b * P.post a :=
  P.centralizes h (P.cross a) (fun t => P.rows_post h t a)

theorem rows_omitted {a : J} (e : ∀ b ∈ H, a.val * b = b * a.val) :
    ∀ b ∈ P.omitted h, P.ρ.rows j a * b = b * P.ρ.rows j a :=
  P.centralizes h (fun b => (P.flip.rows_post j a b).symm)
    (fun b => P.ρ.rows_commute j h (e b b.property))

theorem omitted_cross (e : ∀ a ∈ J, ∀ b ∈ H, a*b = b*a) :
    Cross (F := K) (V := V) (P.omitted h) (P.flip.omitted j) := by
  intro b hb
  exact P.flip.centralizes j (fun a => (P.post_omitted h a.unop.unop _ hb).symm)
    (fun a => (P.rows_omitted h j (e a a.property) _ hb).symm)

variable [H.Normal]

theorem omitted_stable (g : G) {x y : V} (hx : x ∈ space (P.omitted h) y) :
    P.ρ.act g x ∈ space (P.omitted h) (P.ρ.act g y) := by
  obtain ⟨a,ha,rfl⟩ := mem.mp hx
  refine Algebra.adjoin_induction (p := fun a _ => ∀ y, P.ρ.act g (a.unop y) ∈
    space (P.omitted h) (P.ρ.act g y)) ?_ ?_ ?_ ?_ ha y
  · rintro _ (⟨b,rfl⟩ | ⟨t,rfl⟩) v
    · exact mem.mpr ⟨_,P.pre_mem h (op (B.γ g⁻¹ b.unop)),(P.move_pre g b.unop v).symm⟩
    refine mem.mpr ⟨_,P.rows_mem h ⟨_,Subgroup.Normal.conj_mem _ t.property g⁻¹⟩,?_⟩
    rw [Semi.rows_apply,Semi.rows_apply,← P.ρ.act_mul,← P.ρ.act_mul]
    simp only [inv_inv,← mul_assoc,mul_inv_cancel,one_mul]
  · intro r v
    change P.ρ.act g (r • v) ∈ _
    rw [P.ρ.act_smul]
    exact Submodule.smul_mem _ _ (gen _ _)
  · intro a b _ _ ha hb v
    change P.ρ.act g (a.unop v + b.unop v) ∈ _
    rw [map_add]
    exact Submodule.add_mem _ (ha v) (hb v)
  intro a b _ _ ha hb v
  rw [row_mul]
  exact space_le (ha v) (hb _)

def probe : Probe P where
  E := P.omitted h
  left := P.pre_mem h
  commute := P.post_omitted h
  stable g := P.omitted_stable h g

end Anchor
end GI.Auxiliary.SingleExponential.Operators
