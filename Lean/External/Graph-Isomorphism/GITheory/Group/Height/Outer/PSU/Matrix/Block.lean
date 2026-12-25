module

public import GITheory.Group.Height.Outer.PSU.Matrix.Shift
public import GITheory.Group.Height.Outer.PSU.Matrix.Weyl

@[expose] public section

/-!
# Realization of commutators of middle isometries

Extend a middle isometry by the identity on the hyperbolic pair.
The commutator of two such extensions has determinant one, acts on
the translation parameters through its middle block and centralizes
every exchange.
-/

namespace GI.Height.OuterBudget.Unitary

open scoped commutatorElement

variable {F ι : Type*} [Field F]
local notation "L" => ((ι → F) ≃ₗ[F] (ι → F))

def block : L →* (V ι F ≃ₗ[F] V ι F) :=
  MonoidHom.mk' (fun a => (LinearEquiv.refl F F).prodCongr
    (a.prodCongr (LinearEquiv.refl F F))) (by
      intro a b
      exact LinearEquiv.ext (fun _ => rfl))

theorem block_apply (a : L) (v : V ι F) : block a v = (v.1,a v.2.1,v.2.2) := rfl

variable [StarRing F] [Fintype ι]

theorem block_form (a : L) (ha : ∀ x y, B (a x) (a y) = B x y) (v w : V ι F) :
    form (block a v) (block a w) = form v w := by
  simp only [block_apply,form,ha]

theorem block_shift {a : L} (ha : ∀ x y, B (a x) (a y) = B x y)
    (g : SU ι F) (hg : g.val = block a) (x : ι → F) (z : F)
    (h : Admissible x z) (k : Admissible (a x) z) :
    g * shift x z h * g⁻¹ = shift (a x) z k := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [mul_apply,mul_apply,hg,shift_apply,block_apply,block_apply,shift_apply]
  simp only [map_add,map_smul,ha]

theorem block_weyl {a : L} (g : SU ι F) (hg : g.val = block a) (δ : F)
    (hd : δ ≠ 0) (hs : star δ = -δ) :
    g * weyl ι δ hd hs * g⁻¹ = weyl ι δ hd hs := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [mul_apply,mul_apply,hg,weyl_apply,block_apply,block_apply,weyl_apply]

theorem isometry_commutator (a b : L)
    (ha : ∀ x y, B (a x) (a y) = B x y) (hb : ∀ x y, B (b x) (b y) = B x y) :
    ∃ g : SU ι F, (∀ x z h k, g * shift x z h * g⁻¹ = shift (⁅a,b⁆ x) z k) ∧
      ∀ δ hd hs, g * weyl ι δ hd hs * g⁻¹ = weyl ι δ hd hs := by
  have hc : ⁅a,b⁆ ∈ ClassicalGroup.isometries B :=
    Subgroup.commutator_le_self _ (Subgroup.commutator_mem_commutator ha hb)
  have hd : LinearEquiv.det (block ⁅a,b⁆) = 1 := by
    rw [map_commutatorElement,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  let g : SU ι F := ⟨block ⁅a,b⁆,(mem_SU _).mpr ⟨block_form _ hc,hd⟩⟩
  exact ⟨g,block_shift hc g rfl,block_weyl g rfl⟩

end GI.Height.OuterBudget.Unitary
