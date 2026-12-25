module

public import GIReduce.Table.Fixed.Coordinates.Units
public import GIReduce.Table.Fixed.Coordinates.Finder

@[expose] public section

/-!
# A priced deterministic three-cycle finder

Both the call to the quotient algorithm and the conjugacy scans are
internal. The returned charge depends on the actual length of the
terminal listing. Its worst-case polynomial is used only in the proof.
-/

namespace GI.Tables.Fixed.Recognition.Work

open GI.Bound

def scale : Monomial := ((Monomial.mk cutoff 0).plus ⟨0,8⟩).plus ⟨1,1⟩

def extra (r : Rates) := (PrimitiveCost.power scale 44).product ⟨0,r.operation⟩

def base (s : ℕ) := max 16 (s+1)

def search (r : Rates) (d : ℕ) : Finder d where
  find {_A _T} _ _ {s} y :=
    let z := y.search
    (z.hit,units (base s) d z.listed * base s ^ r.operation)

variable {d s N : ℕ}

theorem sizes (hn : 16 ≤ N) :
    N ≤ scale.eval (Scales.mk d).P N ∧ d+2 ≤ scale.eval (Scales.mk d).P N := by
  have hp := (Scales.mk d).P_pos
  have h₁ : (Scales.mk d).P * N ≤ scale.eval (Scales.mk d).P N := by
    apply le_trans _ (Monomial.plus_eval _ _ hp (show 2 ≤ N by omega))
    apply le_trans _ (Nat.le_add_left _ _)
    simp [Monomial.eval]
  exact ⟨(Nat.le_mul_of_pos_left _ hp).trans h₁,
    (Scales.mk d).degree_le_P.trans ((Nat.le_mul_of_pos_right _ (by omega)).trans h₁)⟩

theorem listed (hn : 16 ≤ N) (hs : s+1 ≤ N) :
    listingBound d s ≤ scale.eval (Scales.mk d).P N := by
  have hp := (Scales.mk d).P_pos
  have h₂ : 2 ≤ N := by omega
  apply le_trans _ (Monomial.plus_eval _ _ hp h₂)
  apply le_trans _ (Nat.le_add_right _ _)
  apply le_trans _ (Monomial.plus_eval _ _ hp h₂)
  have hb : 2*s ≤ N^2 := Size.mul (Size.one h₂) (Size.one (show s ≤ N by omega))
  have ht := Nat.pow_le_pow_left hb 4
  rw [← Nat.pow_mul] at ht
  simp only [listingBound,Monomial.eval,pow_zero,mul_one,one_mul]
  exact Nat.add_le_add (Nat.pow_le_pow_left (Scales.mk d).degree_le_P _) ht

theorem priced (r : Rates) : (search r d).Priced (supplement r (extra r)) := by
  intro A T _ _ s z N hn hs
  have hb : base s ≤ N := max_le hn hs
  obtain ⟨hN,hd⟩ := sizes (d := d) hn
  have hm := z.search.bound.trans (listed hn hs)
  have hu := units_bound (hn.trans hN) (hb.trans hN) hd hm
  apply le_trans _ (Monomial.plus_eval r.localPrice.work (extra r) (Scales.mk d).P_pos (by omega))
  apply le_trans _ (Nat.le_add_left _ _)
  rw [extra,Monomial.product_eval,PrimitiveCost.power_eval]
  exact Nat.mul_le_mul hu (by simpa [Monomial.eval] using Nat.pow_le_pow_left hb r.operation)

end GI.Tables.Fixed.Recognition.Work
