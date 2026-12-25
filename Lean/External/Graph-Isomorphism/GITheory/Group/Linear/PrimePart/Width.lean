module

public import GITheory.Group.Linear.PrimePart.Section
public import GITheory.Group.Affine.Multiplicity

@[expose] public section

/-!
# Counting mixed nonabelian factors

From each perfect factor choose a cyclic group of prime order away
from the characteristic. The direct product of these groups is
abelian. Its order records all factors at once, even if there is no
single prime outside the characteristic common to their orders.
-/

namespace GI.Linear.PrimePart

variable {G ι : Type*} [Group G] [Finite G] [Fintype ι] {p n : ℕ}

theorem Capped.product (h : Capped G p n) (hp : p.Prime)
    {T : ι → Type*} [∀ i, Group (T i)] [∀ i, Finite (T i)]
    [∀ i, Nontrivial (T i)] [∀ i, Group.IsPerfect (T i)]
    (f : (∀ i, T i) →* G) (hf : Function.Injective f) :
    2 ^ Nat.card ι ≤ n ^ 13 := by
  choose ℓ hℓ hne hd using fun i => Affine.prime_outside (T i) hp
  have hs (i : ι) : ∃ x : T i, orderOf x = ℓ i := by
    have : Fact (ℓ i).Prime := ⟨hℓ i⟩
    exact exists_prime_orderOf_dvd_card' _ (hd i)
  choose x hx using hs
  let A (i : ι) := Subgroup.zpowers (x i)
  let e : (∀ i, A i) →* ∀ i, T i :=
    MonoidHom.pi fun i => (A i).subtype.comp (Pi.evalMonoidHom (fun j => A j) i)
  have he : Function.Injective e :=
    fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  have : Group.IsSolvable (∀ i, A i) := by
    apply Group.isSolvable_of_comm
    intro y z
    exact funext fun i => mul_comm' (y i) (z i)
  have hu := h.embedded (f.comp e) (hf.comp he)
  have hc : Nat.card (∀ i, A i) = ∏ i, ℓ i := by
    rw [Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ => (Nat.card_zpowers (x i)).trans (hx i)
  have hn : ¬p ∣ ∏ i, ℓ i :=
    hp.coprime_iff_not_dvd.mp (Nat.coprime_prod_right_iff.mpr fun i _ =>
      (Nat.coprime_primes hp (hℓ i)).mpr (hne i).symm)
  rw [hc,(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ hp).mpr (.inr hn)] at hu
  refine le_trans ?_ hu
  rw [Nat.card_eq_fintype_card,← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_le_prod fun i _ => (hℓ i).two_le

theorem Capped.width (h : Capped G p n) (hp : p.Prime)
    {T : ι → Type*} [∀ i, Group (T i)] [∀ i, Finite (T i)]
    [∀ i, Nontrivial (T i)] [∀ i, Group.IsPerfect (T i)]
    (f : (∀ i, T i) →* G) (hf : Function.Injective f) :
    Nat.card ι ≤ 13 * Nat.clog 2 n := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [mul_comm 13,pow_mul]
  exact (h.product hp f hf).trans (Nat.pow_le_pow_left
    (Nat.le_pow_clog (by decide : 1 < 2) n) _)

end GI.Linear.PrimePart
