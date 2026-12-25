module

public import GITheory.Group.Height.Outer.Geck.Diagram.Separation.Basic

@[expose] public section

/-!
# Summing pairings over a full diagram period

Counting the same number of terms for every root gives a symmetric pairing.
Its diagonal is at least two, even after reflecting the root. When a diagram
orbit has full length, the sum agrees with its folded pairing.
-/

noncomputable section

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {e : ℕ}

def pairingSum (D : Diagram b) (n : ℕ) (i j : ι) : ℤ :=
  ∑ m ∈ Finset.range n, P.pairing i ((D.root ^ m) j)

variable [Finite ι]

theorem pairingSum_eq_fold (D : Diagram b) {n : ℕ} (i j : ι) (hj : (orbit D j).card = n) :
    pairingSum D n i j = fold D i j := by
  rw [fold_period,hj]
  rfl

variable [P.IsReduced]

theorem fold_period_exists (h : TwistedType b e) (D : Diagram b) :
    ∃ n : ℕ, (n = 2 ∨ n = 3) ∧ D.root ^ n = 1 ∧
      ∀ i, (orbit D i).card = 1 ∨ (orbit D i).card = n := by
  have he : ∃ n : ℕ, (n = 2 ∨ n = 3) ∧ D.root ^ n = 1 := by
    rcases (twisted_base_data h D).2 with ht | ht
    · refine ⟨2,Or.inl rfl,?_⟩
      ext i
      rw [sq,Equiv.Perm.mul_apply]
      exact diagram_order_two D ht i
    · refine ⟨3,Or.inr rfl,?_⟩
      ext i
      rw [pow_succ',sq,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
      exact diagram_order_three D ht i
  obtain ⟨n,hn,hp⟩ := he
  refine ⟨n,hn,hp,fun i => ?_⟩
  have hn' : Nat.Prime n := by rcases hn with rfl | rfl <;> decide
  exact (Nat.dvd_prime hn').mp ((orbit_pow_eq_iff D i n).mp (by rw [hp]; rfl))

theorem pairingSum_lower (h : TwistedType b e) (D : Diagram b) {n : ℕ} (hn : 0 < n)
    (i : ι) : 2 ≤ pairingSum D n i i := by
  have hn' (m : ℕ) (_ : m ∈ Finset.range n) : 0 ≤ P.pairing i ((D.root ^ m) i) := by
    by_cases he : (D.root ^ m) i = i
    · rw [he,P.pairing_same]
      decide
    · rw [orbit_pairing h D i m he]
  have h0 := Finset.single_le_sum hn' (Finset.mem_range.mpr hn)
  simpa [pairingSum] using h0

theorem pairingSum_symmetric (h : TwistedType b e) (D : Diagram b) {n : ℕ}
    (hn : n = 2 ∨ n = 3) (hp : D.root ^ n = 1) (i j : ι) :
    pairingSum D n i j = pairingSum D n j i := by
  have hs (m k : ℕ) (he : m + k = n) :
      P.pairing i ((D.root ^ m) j) = P.pairing j ((D.root ^ k) i) := by
    rw [laced_symmetric h.vertex.1,← (diagramPower D k).pairing ((D.root ^ m) j) i,
      diagramPower_root,← Equiv.Perm.mul_apply,← pow_add,add_comm k m,he,hp]
    rfl
  have hz := laced_symmetric h.vertex.1 i j
  rcases hn with rfl | rfl
  · have h1 := hs 1 1 rfl
    simp only [pairingSum,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      pow_zero,Equiv.Perm.one_apply,hz,h1]
  · have h1 := hs 1 2 rfl
    have h2 := hs 2 1 rfl
    simp only [pairingSum,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      pow_zero,Equiv.Perm.one_apply,hz,h1,h2]
    omega

theorem pairingSum_reflect (h : TwistedType b e) (D : Diagram b) (n : ℕ) (i x : ι) :
    pairingSum D n (P.reflectionPerm x i) (P.reflectionPerm x i) =
      pairingSum D n i i - P.pairing i x * pairingSum D n i x -
      P.pairing i x * (pairingSum D n x i - P.pairing i x * pairingSum D n x x) := by
  have he (m : ℕ) :
      P.pairing (P.reflectionPerm x i) ((D.root ^ m) (P.reflectionPerm x i)) =
      P.pairing i ((D.root ^ m) i) - P.pairing i x * P.pairing i ((D.root ^ m) x) -
      P.pairing i x * (P.pairing x ((D.root ^ m) i) -
        P.pairing i x * P.pairing x ((D.root ^ m) x)) := by
    rw [← diagramPower_root,← (diagramPower D m).reflect,pairing_reflect,
      laced_pairing_reflect_right h.vertex.1,laced_pairing_reflect_right h.vertex.1,
      (diagramPower D m).pairing]
  simp only [pairingSum,he,Finset.sum_sub_distrib,← Finset.mul_sum]

end GI.Geck.Bruhat

end
