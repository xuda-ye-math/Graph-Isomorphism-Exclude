module

public import GITheory.Group.Linear.Family.Split
public import GITheory.Vector.Homogeneous.Quartic.Residual.Rank

@[expose] public section

/-!
# Dimension used by commuting perfect groups

On a simple constituent the dimension grows exponentially in the number
of active factors. In a reducible representation the factors can be
partitioned between a submodule and its quotient. The linear lower bound
survives this partition even in positive characteristic.
-/

namespace GI.Linear.Family

private theorem twice_le_pow (n : ℕ) : 2 * n ≤ 2 ^ n := by
  cases n with
  | zero => decide
  | succ n =>
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_self (by decide : 1 < 2))

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, Group.IsPerfect (G i)]
    {F : Type*} [Field F]

theorem active_rank (V : Type*) [AddCommGroup V] [Module F V] [Finite V]
    (s : Finset ι) (f : ∀ i, G i →* (V ≃ₗ[F] V)) (ha : Active s f) (hc : Commuting s f) :
    2 * s.card ≤ Module.finrank F V := by
  classical
  rcases s.eq_empty_or_nonempty with he | ⟨i,hi⟩
  · rw [he,Finset.card_empty,Nat.mul_zero]
    exact Nat.zero_le _
  by_cases hs : Simple s f
  · have : Nontrivial V := ha.nontrivial hi
    exact (twice_le_pow _).trans (hs.rank_floor ha hc)
  obtain ⟨U,hu,hb,ht,_⟩ := exists_minimal hs
  obtain ⟨t,u,hts,hus,hd,he,hat,hau⟩ := hu.split ha
  have hdim := U.finrank_quotient_add_finrank
  have hp : Module.finrank F U ≠ 0 := mt Submodule.finrank_eq_zero.mp hb
  have hlt := Submodule.finrank_lt ht
  have hlt' : Module.finrank F (V ⧸ U) < Module.finrank F V := by omega
  have h1 := active_rank U t hu.restrict hat ((hu.restrict_commuting hc).mono hts)
  have : Finite (V ⧸ U) := Finite.of_surjective _ U.mkQ_surjective
  have h2 := active_rank (V ⧸ U) u hu.quotient hau ((hu.quotient_commuting hc).mono hus)
  rw [← he,Finset.card_union_of_disjoint hd]
  omega
termination_by Module.finrank F V

end GI.Linear.Family
