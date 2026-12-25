module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Binomial
public import GITheory.Abelian.Letters.Support

@[expose] public section

/-!
# Choosing the retained letters for a single alternating group

Apply the six-letter template with just one factor. Each pointwise
stabilizer element has a lift fixing the same nonzero vector.
-/

namespace GI.Vector.Coordinates.Alternating

open GI.Abelian.Letters Module

abbrev degree (n : ℕ) (_ : Unit) := n

variable {F H U : Type} [Field F] [Group H] [AddCommGroup U] [Module F U]
  [Module.Finite F U] [Nontrivial U] {n : ℕ}

theorem retain (hn : 6 ≤ n) (L : Lift H (Alt (degree n)) (End F U)) :
    ∃ B : Finset (Fin n), (B.card = n ∨ B.card + 5 ≤ n) ∧
      2^B.card * n.choose B.card ≤ (finrank F U)^32 ∧
      ∃ v : U, v ≠ 0 ∧ ∀ g : Alt (degree n), (∀ x ∈ B, (g ()).val x = x) →
        ∃ a : H, L.q a = g ∧ (L.f a).val v = v := by
  classical
  let m := degree n
  let T := template F
  obtain ⟨s,hs⟩ := ((T.system m).blocks L).exists_maximal
  let k := (fiber s ()).card
  have hk : k ≤ n / 6 := fiber_le m s ()
  have he : k = s.card := by simpa [k] using card_fiber s
  have hb : (n/6).choose k * 2^k ≤ (finrank F U)^2 := by
    have h := T.dimension_bound L s (order_nonzero F) hs
    rw [← he] at h
    simpa only [Finset.univ_unique,Finset.prod_singleton] using h
  have hcost : ((n/6).choose k * 2^k)^16 ≤ (finrank F U)^32 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hb 16
  by_cases hd : n ≤ 16*k
  · obtain ⟨v,hv⟩ := exists_ne (0 : U)
    refine ⟨Finset.univ,Or.inl (by simp),?_,v,hv,?_⟩
    · simpa only [Finset.card_univ,Fintype.card_fin] using (dense hk hd).trans hcost
    intro g hg
    refine ⟨1,?_,by rw [map_one]; rfl⟩
    rw [map_one]
    exact (funext fun u => Subtype.ext (Equiv.Perm.ext fun x => by
      cases u
      exact hg x (Finset.mem_univ x)) : g = 1).symm
  have hlt : k < n / 6 := by omega
  have hcard : (reserve m s ()).card = 6*k := by
    have hne : (fiber s ()).card ≠ sizes m () := hlt.ne
    rw [reserve,ite_eq_right hne,selected_card]
  refine ⟨reserve m s (),Or.inr (by omega),?_,?_⟩
  · rw [hcard]
    exact (sparse (not_le.mp hd)).trans hcost
  obtain ⟨u,hu⟩ := DFunLike.ne_iff.mp hs.nonzero
  refine ⟨T.picked m s L u,hu,?_⟩
  intro g hg
  have hp : g ∈ pointGroup m (reserve m s) := by
    intro i
    cases i
    exact hg
  obtain ⟨a,ha,hq⟩ := T.point_lifts m s L hs hp
  exact ⟨a,hq,DFunLike.congr_fun (show (L.f a).val * T.picked m s L =
    T.picked m s L from ha) u⟩

end GI.Vector.Coordinates.Alternating
