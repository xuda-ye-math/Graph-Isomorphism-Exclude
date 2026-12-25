module

public import GITheory.Group.Geck.Fixed

@[expose] public section

/-!
# Diagram twists over the standard finite fields

The coefficient map is the q-power Frobenius on the field with
q^e elements. A copy of the q-element field fixed pointwise by
this map is constructed using the divisibility of extension degrees.
-/

noncomputable section
namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} {p m e : ℕ} [Fact p.Prime]

theorem subfield (p : ℕ) [Fact p.Prime] (hm : 0 < m) (he : 0 < e) :
    ∃ δ : GaloisField p m →+* GaloisField p (m*e),
      (∀ a, iterateFrobeniusEquiv _ p m (δ a) = δ a) ∧
      Nat.card (GaloisField p (m*e)) = Nat.card (GaloisField p m)^e := by
  have hn := Nat.mul_pos hm he
  have ht : Module.finrank (ZMod p) (GaloisField p m) ∣
      Module.finrank (ZMod p) (GaloisField p (m*e)) := by
    rw [GaloisField.finrank p hm.ne',GaloisField.finrank p hn.ne']
    exact dvd_mul_right _ _
  obtain ⟨δ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd ht
  refine ⟨δ.toRingHom,fun a => ?_,?_⟩
  · let _ := Fintype.ofFinite (GaloisField p m)
    rw [iterateFrobeniusEquiv_def,← map_pow,← GaloisField.card p m hm.ne',
      Nat.card_eq_fintype_card,FiniteField.pow_card]
  · rw [GaloisField.card p _ hn.ne',GaloisField.card p _ hm.ne',pow_mul]

namespace Diagram

universe u
variable (D : Diagram b) [Fintype ι] [P.IsReduced] {i : b.support} {T : Type u} [Group T]

def standard (p m e : ℕ) [Fact p.Prime] : Subgroup (group b (GaloisField p (m*e))) :=
  D.subgroup (iterateFrobeniusEquiv _ p m)

theorem standard_bound (hm : 0 < m) (he : 0 < e) (hi : Long P i) (hd : D.base i = i)
    (q : D.standard p m e →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (D.standard p m e)) :
    Simple.BoundedRoot.{u,0} T (e*(b.support.card + Nat.card ι)^2) := by
  obtain ⟨δ,hδ,ht⟩ := subfield p hm he
  exact D.fixed_bound _ δ hδ hi hd ht.le q hq hk

theorem standard_degree [Finite T] [Nontrivial T] {d : ℕ}
    (hm : 0 < m) (he : 0 < e) (hi : Long P i) (hd : D.base i = i)
    (q : D.standard p m e →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (D.standard p m e)) (ha : EmbedsSym d T) :
    p^m ≤ 2*d ∧ Nat.card T ≤ d^(2*(e*(b.support.card + Nat.card ι)^2)) := by
  obtain ⟨δ,hδ,ht⟩ := subfield p hm he
  rw [← GaloisField.card p m hm.ne']
  exact D.fixed_degree _ δ hδ hi hd ht.le q hq hk ha

end Diagram
end GI.Geck
end
