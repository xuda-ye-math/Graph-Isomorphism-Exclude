module

public import GIReduce.Bound.Height.AlignedTables.Numbered

@[expose] public section

/-!
# Width of a panel built from independent local displays

Allow a constant number of powers of the current measure for the
packet index. Each row has room for one extra copy of its local
alphabet, including the case of a zero local logarithm. The resulting
panel still fits the ordinary paired comparison at the same exponent.
-/

namespace GI.Faithful.Linked.Panel

open GI.Bound GI.Simple GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Stage GI.Tables.Size

variable {d a s k w : ℕ} {u : Internal d} {F : Frame u}

theorem heavy_degree (ha : 126 ≤ a) (hk : k ≤ u.measure^(13*12))
    (hw : w ≤ (F.maxLog + 1) * (Scales.mk d).P^(33+a)) :
    k ≤ (degreePower a).eval (Scales.mk d).P u.measure ∧
    k*w ≤ (degreePower a).eval (Scales.mk d).P u.measure := by
  have h₂ := (by decide : 2 ≤ 16).trans u.min_measure
  have h₁ := one ((by decide : 1 ≤ 16).trans u.min_measure)
  have hf : F.maxLog+1 ≤ u.measure^3 := plus h₂ F.maxLog_measure h₁
  rw [degree_eval,mul_pow,show sparseExponent a 0 = 33 + a by simp [sparseExponent]]
  refine ⟨hk.trans ((Nat.pow_le_pow_right (by omega) (by omega : 13*12 ≤ 33+a)).trans
    (Nat.le_mul_of_pos_left _ (pow_pos (Scales.mk d).P_pos _))),?_⟩
  apply (Nat.mul_le_mul hk (hw.trans (Nat.mul_le_mul_right _ hf))).trans
  rw [← Nat.mul_assoc,← pow_add,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

variable {G H Q : Type} [Group G] [Group H] [Group Q] {D : Window Q k (k*w)}
    (P : Panel D G) (B : Panel D H) (M : Numbered d (s+k*w) G)
    (N : Numbered d (s+k*w) H) (U : Numbered d s Q)

theorem heavy_width (ha : 126 ≤ a) (hs : s ≤ u.measure) (hk : k ≤ u.measure^(13*12))
    (hw : w ≤ (F.maxLog + 1) * (Scales.mk d).P^(33+a)) :
    (P.paired B M N U).width ≤ (inputPower a).eval (Scales.mk d).P u.measure := by
  obtain ⟨hc,hn⟩ := heavy_degree ha hk hw
  have lo := measure_le (j := u) a
  have h16 := u.min_measure.trans lo
  have h₂ := (by decide : 2 ≤ 16).trans h16
  have h₁ := one ((by decide : 1 ≤ 16).trans h16)
  have hb := hs.trans lo
  have hl := plus h₂ (one hb) (one hn)
  have hm := plus h₂ hl hl
  have hg := ((M.product N).subgroup _ _ (P.listPairs_eq B M N U)).reduced_bound
  have hd := Nat.pow_le_pow_left hm 2
  rw [← pow_mul] at hd
  rw [inputPower,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  apply ((P.paired B M N U).diagonal 1 1).width_le
  · exact h16.trans (Nat.le_self_pow (by decide) _)
  · exact up h₂ (plus h₂ hm h₁) (by decide)
  · exact up h₂ (plus h₂ (one hb) h₁) (by decide)
  · exact up h₂ (plus h₂ (one hc) h₁) (by decide)
  · exact up h₂ (plus h₂ (mul (one hn) (one hn)) h₁) (by decide)
  · exact up h₂ (hg.trans hd) (by decide)
  exact up h₂ (U.reduced_bound.trans (Nat.pow_le_pow_left hb 2)) (by decide)

theorem heavy_rows (hr : ∀ i, Nat.card {p : Fin (k*w) // D.owner p = i} ≤ w) :
    ∀ i, Nat.card ((P.paired B M N U).B.fiber i) ≤ w := by
  intro i
  exact (Nat.card_le_card_of_injective
    (fun p : (P.twin B).fiber i => (⟨p.val,p.property.1⟩ : {p : Fin (k*w) // D.owner p = i}))
    (fun _ _ h => Subtype.ext (congrArg (fun p : {p : Fin (k*w) // D.owner p = i} =>
      p.val) h))).trans (hr i)

end GI.Faithful.Linked.Panel
