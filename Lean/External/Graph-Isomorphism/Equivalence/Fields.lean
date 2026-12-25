module

public import Equivalence.Diagram

@[expose] public section

/-!
# Transport to the standard finite field

The catalogue permits any finite field of the prescribed cardinality.
An isomorphism to the standard field takes each generator to the one with
the transported parameter. We can therefore compare two endomorphisms
on the generators even when their codomains use different coordinates.
-/

noncomputable section

namespace GI.Equivalence

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley

variable {K L : Type} [Field K] [Field L]

def changeField (τ : Tag) (e : K ≃+* L) : adjointGroup τ K ≃* adjointGroup τ L where
  toFun g := ⟨baseChangeGL (e : K →+* L) g.val, baseChangeGL_mem_adjointGroup _ g.property⟩
  invFun g := ⟨baseChangeGL (e.symm : L →+* K) g.val, baseChangeGL_mem_adjointGroup _ g.property⟩
  left_inv g := Subtype.ext (by
    change baseChangeGL (e.symm : L →+* K) (baseChangeGL (e : K →+* L) g.val) = g.val
    rw [baseChangeGL_baseChangeGL, RingEquiv.symm_comp, baseChangeGL_id])
  right_inv g := Subtype.ext (by
    change baseChangeGL (e : K →+* L) (baseChangeGL (e.symm : L →+* K) g.val) = g.val
    rw [baseChangeGL_baseChangeGL, RingEquiv.comp_symm, baseChangeGL_id])
  map_mul' g h := Subtype.ext (map_mul (baseChangeGL (e : K →+* L)) g.val h.val)

variable {τ : Tag}

theorem changeField_x (e : K ≃+* L) (i : Fin τ.rank) (c : K) :
    changeField τ e (xElement i c) = xElement i (e c) :=
  Subtype.ext (baseChangeGL_xUnit (e : K →+* L) i c)

theorem changeField_y (e : K ≃+* L) (i : Fin τ.rank) (c : K) :
    changeField τ e (yElement i c) = yElement i (e c) :=
  Subtype.ext (baseChangeGL_yUnit (e : K →+* L) i c)

theorem adjoint_ext {G : Type} [Group G] (f g : adjointGroup τ K →* G)
    (hx : ∀ i c, f (xElement i c) = g (xElement i c))
    (hy : ∀ i c, f (yElement i c) = g (yElement i c)) : f = g := by
  apply MonoidHom.ext
  rintro ⟨z, hz⟩
  unfold adjointGroup at hz
  induction hz using Subgroup.closure_induction with
  | mem m hm =>
    obtain ⟨i, c, h | h⟩ := hm
    · obtain rfl : m = xUnit τ K i c := Units.ext (h.trans (coe_xUnit i c).symm)
      exact hx i c
    · obtain rfl : m = yUnit τ K i c := Units.ext (h.trans (coe_yUnit i c).symm)
      exact hy i c
  | one => exact (map_one f).trans (map_one g).symm
  | mul u v hu hv h₁ h₂ =>
    change f (⟨u,hu⟩ * ⟨v,hv⟩) = g (⟨u,hu⟩ * ⟨v,hv⟩)
    rw [map_mul, map_mul, h₁, h₂]
  | inv u hu h =>
    change f (⟨u,hu⟩⁻¹) = g (⟨u,hu⟩⁻¹)
    rw [map_inv, map_inv, h]

/-- Use the internal commutator group in the target. The upstream
construction takes the subgroup commutator in the ambient group. -/
def derivedEquiv {G H : Type} [Group G] [Group H] {A : Subgroup G} (e : A ≃* H) :
    ↥⁅A,A⁆ ≃* commutator H :=
  (((commutator A).equivMapOfInjective A.subtype A.subtype_injective).trans
    (MulEquiv.subgroupCongr A.map_subtype_commutator)).symm.trans
    ((e.subgroupMap (commutator A)).trans (MulEquiv.subgroupCongr (by
      rw [map_commutator_eq, MonoidHom.range_eq_top.mpr e.surjective, commutator_def])))

end GI.Equivalence
