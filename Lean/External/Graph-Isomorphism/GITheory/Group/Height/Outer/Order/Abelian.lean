module

public import GITheory.Group.Height.Outer.Order.Torus
public import GITheory.Group.Height.Outer.Orthogonal.Cover.Transport

@[expose] public section

/-!
# A uniform order bound for the orthogonal abelianization

An abelian quotient in dimension at least seven is already a quotient of
the isometry group of a nondegenerate complement of codimension two.
In dimensions at most six the matrix-entry count suffices.
-/

namespace GI.Height.OuterBudget.Quad.Full

open GI.Orthogonal

variable {F V A : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [Finite V] {Q : QuadraticForm F V} [CommGroup A]

theorem abelian_quotient (hd : Q.polarBilin.Nondegenerate) (p : group Q →* A)
    (hp : Function.Surjective p) : Nat.card A ≤ (Nat.card F)^36 := by
  generalize hn : Module.finrank F V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hs : n ≤ 6
    · let _ : Finite (group Q) := Finite.of_injective (fun g : group Q => g.val.toFun)
        (fun _ _ he => Subtype.ext (LinearEquiv.ext (congrFun he)))
      let _ := Module.Finite.of_finite (R := F) (M := V)
      have ho := Simple.linear_order (fun g : group Q => g.val.toLinearMap)
        (LinearEquiv.toLinearMap_injective.comp Subtype.val_injective) p hp
      rw [Module.natCard_eq_pow_finrank (K := F) (V := V),← pow_mul,hn] at ho
      exact ho.trans (Nat.pow_le_pow_right Nat.card_pos (Nat.mul_le_mul hs hs))
    have hQ : Q.radical = ⊥ := by
      apply (Submodule.eq_bot_iff _).mpr
      intro x hx
      exact hd.1 x fun y => LinearMap.congr_fun hx.2 y
    obtain ⟨P⟩ := plane hQ (by omega)
    have ht := P.dimension
    have hr : Regular P.tail := ⟨P.nondegenerate hd,by omega,Or.inr (by omega),by omega⟩
    let e : group (form P.tail) ≃* group Q :=
      ((transport P.coords).subgroupMap _).trans
        (MulEquiv.subgroupCongr (transport_group P.coords P.value))
    have hs' := tail_surjective (p.comp e.toMonoidHom) hr (by omega) (hp.comp e.surjective)
    exact ih (Module.finrank F P.rest) (by omega) hr.nondeg _ hs' rfl

theorem abelianization (hd : Q.polarBilin.Nondegenerate) :
    Nat.card (Group.Abelianization (group Q)) ≤ (Nat.card F)^36 :=
  abelian_quotient hd Group.Abelianization.of (QuotientGroup.mk'_surjective (commutator (group Q)))

omit [Finite F] [Finite V] in
theorem same_class {g h : group Q} (he : Group.Abelianization.of g = Group.Abelianization.of h) :
    g.val * h.val⁻¹ ∈ ⁅group Q,group Q⁆ := by
  have hx : g * h⁻¹ ∈ commutator (group Q) := by
    rw [← Group.Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  rw [← Subgroup.map_subtype_commutator]
  exact ⟨_,hx,rfl⟩

end GI.Height.OuterBudget.Quad.Full
