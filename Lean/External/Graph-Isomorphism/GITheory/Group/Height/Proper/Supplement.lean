module

public import GITheory.Group.Height.Transport

@[expose] public section

/-!
# Paid tests survive restriction to a supplement

If `A F = P`, the two groups have the same image modulo `F`. So do all
their corresponding residuals. A controlling element in `A` differs by
an element of `F` from a controlling element in `P`. This transfers the
price bound without assuming height monotonicity for arbitrary subgroups.
-/

namespace GI.Height

open Function Subgroup

variable {P T : Type} [Group P] [Group T] {A F : Subgroup P} [F.Normal]
    {p : F →* T} {j : ℕ}

theorem Controls.mul {a b : P} (ha : Controls p a) (hb : Controls p b) :
    Controls p (a*b) := by
  constructor
  · intro x hx
    rw [map_mul,MulAut.mul_apply]
    exact ha.kernel _ (hb.kernel _ hx)
  intro ht
  obtain ⟨u,hu⟩ := ha.inner ht
  obtain ⟨v,hv⟩ := hb.inner ht
  refine ⟨u*v,fun x => ?_⟩
  rw [map_mul,MulAut.mul_apply,hu,hv,mul_inv_rev]
  simp only [mul_assoc]

namespace Proper

def upper (A F : Subgroup P) [F.Normal] : A →* P ⧸ F :=
  (QuotientGroup.mk' F).comp A.subtype

theorem upper_ker (A F : Subgroup P) [F.Normal] :
    (upper A F).ker = F.subgroupOf A := by
  ext a
  exact QuotientGroup.eq_one_iff a.val

theorem upper_onto (h : A ⊔ F = ⊤) : Surjective (upper A F) := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective F y
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_right.mp
    (show x ∈ A ⊔ F from h.symm ▸ mem_top x)
  refine ⟨⟨a,ha⟩,?_⟩
  rw [map_mul,(show QuotientGroup.mk' F b = 1 from (QuotientGroup.eq_one_iff b).mpr hb),mul_one]
  rfl

noncomputable def upperEquiv (h : A ⊔ F = ⊤) : (A ⧸ F.subgroupOf A) ≃* (P ⧸ F) :=
  (QuotientGroup.quotientMulEquivOfEq (upper_ker A F).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (upper_onto h))

variable [Finite P]

theorem residual_factor (h : A ⊔ F = ⊤) (a : A) (ha : a ∈ residual j A) :
    ∃ g ∈ residual j P, ∃ x ∈ F, g*x = a.val := by
  have hg : upper A F a ∈ (residual j P).map (QuotientGroup.mk' F) := by
    rw [residual.map _ (QuotientGroup.mk'_surjective F),← residual.map _ (upper_onto h)]
    exact ⟨a,ha,rfl⟩
  obtain ⟨g,hg,he⟩ := hg
  exact ⟨g,hg,_,QuotientGroup.eq.mp he,mul_inv_cancel_left _ _⟩

theorem upper_at (h : A ⊔ F = ⊤) (ha : At j (P ⧸ F)) :
    At j (A ⧸ F.subgroupOf A) :=
  ha.equiv (upperEquiv h).symm

theorem controls (h : A ⊔ F = ⊤) (hp : Paid j p)
    (a : A) (ha : a ∈ residual (j-price T) A) : Controls p a.val := by
  obtain ⟨g,hg,x,hx,he⟩ := residual_factor h a ha
  rw [← he]
  exact ((paid_iff.mp hp).2 g hg).mul (Controls.of_mem p hx)

def coord (A : Subgroup P) (p : F →* T) : F.subgroupOf A →* T :=
  p.comp (restrict A.subtype (show F.subgroupOf A ≤ F.comap A.subtype from le_rfl))

theorem paid (h : A ⊔ F = ⊤) (hp : Paid j p) : Paid j (coord A p) := by
  apply paid_iff.mpr
  exact ⟨hp.1,fun a ha => (controls h hp a ha).pull (f := A.subtype) le_rfl⟩

end Proper
end GI.Height
