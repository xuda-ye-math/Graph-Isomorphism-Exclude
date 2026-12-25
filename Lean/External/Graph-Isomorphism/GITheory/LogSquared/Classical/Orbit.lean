module

public import GITheory.LogSquared.Classical.Descent

@[expose] public section

/-!
# A short rational orbit for the special linear group

For every genuine cross-characteristic representation in natural
degree at least three there is a nonzero vector with at most h^18
images. Irreducibility is needed only for the spanning conclusion.
-/

namespace GI.LogSquared.Classical.Natural
open Matrix Module

universe v
variable {p : ℕ} [Fact p.Prime] {F K : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    [Field K] {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Nontrivial V]

omit [Nontrivial V] in
theorem active_estimate {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (hp : (p : K) ≠ 0) (P : Pair ι F K V) (ha : P.Active) :
    p ≤ Nat.card F ∧ Nat.card F^Fintype.card ι ≤ p*finrank K V := by
  obtain ⟨u,y,hy⟩ := ha
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod p)
    (show u ≠ 0 from by rintro rfl; exact hy (zero _ _))
  have hk : f ≠ 0 := fun he => zero_ne_one (α := ZMod p) (by rw [he] at hf; exact hf)
  obtain ⟨hw,hd⟩ := P.drop hp hy hk
  have pos : 0 < finrank K (cell P.translation f) :=
    Nat.pos_of_ne_zero fun hz => hw (Submodule.finrank_eq_zero.mp hz)
  have hpq := Nat.card_le_card_of_injective _ (algebraMap (ZMod p) F).injective
  rw [Nat.card_zmod] at hpq
  exact ⟨hpq,(Nat.le_mul_of_pos_right _ pos).trans hd⟩

theorem Chain.short {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (h : Chain.{v} p ι F K) (hi : 2 ≤ Fintype.card ι) (hp : (p : K) ≠ 0)
    (ρ : SpecialLinearGroup (Unit ⊕ ι) F →* (V ≃ₗ[K] V)) :
    ∃ x : V, x ≠ 0 ∧ Covered (images ρ x) ((finrank K V)^18) := by
  let _ : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hi
  obtain ⟨x,hx,n,hn,hr⟩ := h.full ρ
  refine ⟨x,hx,?_⟩
  by_cases ha : (Pair.ofFull ρ).Active
  · obtain ⟨hpq,hd⟩ := active_estimate hp (Pair.ofFull ρ) ha
    have hpr : Nat.Prime p := Fact.out
    exact hn.mono (hr.polynomial hpr.pos (hpr.two_le.trans hpq) hpq hi (show 0 < 1 by decide) (by rw [mul_one]; exact hd))
  exact (Covered.singleton x (f := images ρ x) (fun g => by
    rw [images,inactive ρ ha]; rfl)).mono (Nat.pow_pos finrank_pos)

theorem short_orbit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hi : 3 ≤ Fintype.card ι) (hp : (p : K) ≠ 0)
    (ρ : SpecialLinearGroup ι F →* (V ≃ₗ[K] V)) :
    ∃ x : V, x ≠ 0 ∧ Covered (images ρ x) ((finrank K V)^18) := by
  obtain ⟨κ,_,_,_,hk,h⟩ := build.{v} F hp (Fintype.card ι-2)
  have hc : Fintype.card (Unit ⊕ κ) = Fintype.card ι := by
    rw [Fintype.card_sum,Fintype.card_unit,hk]
    omega
  let e := SpecialLinearGroup.reindex F (Fintype.equivOfCardEq hc)
  obtain ⟨x,hx,hs⟩ := h.short (by omega) hp (ρ.comp e.toMonoidHom)
  refine ⟨x,hx,hs.pull id (fun a => ?_)⟩
  obtain ⟨b,rfl⟩ := e.surjective a
  exact ⟨b,rfl⟩

end GI.LogSquared.Classical.Natural
