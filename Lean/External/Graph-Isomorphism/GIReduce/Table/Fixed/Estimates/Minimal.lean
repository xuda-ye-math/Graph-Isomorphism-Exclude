module

public import GIReduce.Table.Fixed.Image
public import GITheory.Group.Simple.Conjugation
public import GITheory.Group.Simple.Orbits

@[expose] public section

/-!
# Multiplicity for the first nonabelian chief factor

Every nontrivial normal subgroup of the primitive image is transitive.
When this first layer is nonabelian the number of simple factors is
bounded by the binary logarithm of the degree, with no classification
or assumption about the higher layers.
-/

namespace GI.Tables.Fixed

variable {H T ι : Type} [Group H] [Group T] [Finite ι] [Nonempty ι]

noncomputable def renumberPower (ι T : Type) [Finite ι] [Group T] :
    (ι → T) ≃* (Fin (Nat.card ι) → T) where
  toEquiv := (Finite.equivFin ι).arrowCongr (Equiv.refl T)
  map_mul' _ _ := rfl

theorem Factor.ShortPower.of_equiv {B U : Subgroup H} [B.Normal]
    [IsSimpleGroup T] [Group.IsPerfect T] {N : ℕ}
    (e : ChiefStep.sectionGroup B U ≃* (ι → T)) (h : Nat.card ι ≤ 3 * Nat.clog 2 N) :
    Factor.ShortPower B U N :=
  ⟨T,inferInstance,inferInstance,inferInstance,Nat.card ι,Nat.card_pos,h,
    ⟨e.trans (renumberPower ι T)⟩⟩

theorem short_minimal {d k} (x : ImageTask d k) (U : Subgroup x.P) [U.Normal]
    (h : MinimalNormal U) (hna : ¬ IsMulCommutative U) : Factor.ShortPower ⊥ U x.N := by
  obtain ⟨S,_,_,_,_,I,_,_,⟨e⟩⟩ := h.power hna
  let ρ := RightAction.ofPerm x.P.subtype
  have hf : Function.Injective ρ.toPerm := by
    rw [RightAction.toPerm_ofPerm]
    exact x.P.subtype_injective
  have ht := x.primitive.normal_transitive hf U h.nontrivial
  have := x.primitive.nontrivial
  obtain ⟨a⟩ := Nontrivial.to_nonempty (α := Fin x.b)
  have hcard := (Simple.transitive_product (Simple.powerAction ρ e)
    (Simple.power_transitive e ht) (Simple.power_faithful e hf) a).1
  rw [Nat.card_fin] at hcard
  have hsize := (Nat.le_log_of_pow_le (by decide : 1 < 2) (hcard.trans x.rows)).trans
    (Nat.log_le_clog _ _)
  have hi : Function.Injective (QuotientGroup.mk' (⊥ : Subgroup x.P)) :=
    (MonoidHom.ker_eq_bot_iff _).mp (QuotientGroup.ker_mk' _)
  exact Factor.ShortPower.of_equiv ((U.equivMapOfInjective _ hi).symm.trans e) (by omega)

end GI.Tables.Fixed
