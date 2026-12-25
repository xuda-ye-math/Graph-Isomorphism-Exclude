module

public import GIMachine.First.Wreath.Values

@[expose] public section

/-!
# Lifted exchanges

The product uses the representative of the cross cell on the left
and the inverse matched representative on the right. A repeated
index still follows the first branch of the exchange definition.
-/

namespace GI.RAM.First.Blocks

open GI.Tables GI.Faithful Formula

def delta (s : ℕ) (a b : Bits) (j : ℕ) :=
  representative s a (inverse s (representative s b) j)

def bridge (s i j : ℕ) (a b : Bits) (k x : ℕ) :=
  if k = i then delta s a b x else
    if k = j then inverse s (delta s a b) x else x

def exchangeRow (s q i j : ℕ) (a b : Bits) :=
  emit s q (swap i j) (bridge s i j a b)

variable {G : Type} [Group G] {s q d : ℕ}

def tagged (R : Numbered d s G) (a : GeneratorCoset G) :=
  Meet.tag (some (a.project R.action))

theorem delta_eq (R : Numbered d s G) (a b : GeneratorCoset G) (j : Fin s) :
    delta s (tagged R a) (tagged R b) j.val = (R.action (a.rep * b.rep⁻¹) j).val := by
  rw [delta,tagged,tagged,inverse_eq _ _ (representative_eq R b),
    representative_eq,map_mul,map_inv,Equiv.Perm.mul_apply]

theorem exchangeRow_eq (R : Numbered d s G) (i j : Fin q) (a b : GeneratorCoset G) :
    exchangeRow s q i.val j.val (tagged R a) (tagged R b) =
      row R q (exchange i j (a.rep*b.rep⁻¹)) := by
  apply emit_eq _ _ _ _ (swap_eq i j)
  intro k x
  unfold exchange
  dsimp only
  by_cases h : k = i
  · subst k
    rw [bridge,ite_eq_left rfl,ite_eq_left rfl,delta_eq]
  · rw [bridge,ite_eq_right (mt Fin.ext h),ite_eq_right h]
    by_cases e : k = j
    · subst k
      rw [ite_eq_left rfl,ite_eq_left rfl,inverse_eq _ _ (delta_eq R a b),map_inv]
    · rw [ite_eq_right (mt Fin.ext e),ite_eq_right e,map_one]
      rfl

variable {α : Type} {Γ : Context α} {s q i j k x : α → ℕ} {a b : α → Bits}

theorem delta_num (hs : Num Γ s) (ha : Word Γ a) (hb : Word Γ b) (hx : Num Γ x) :
    Num Γ (fun z => delta (s z) (a z) (b z) (x z)) :=
  representative_num hs ha (inverse_num hs (f := fun z => representative (s z) (b z))
    (representative_num hs.lift hb.lift (Num.index Γ)) hx)

theorem bridge_num (hs : Num Γ s) (hi : Num Γ i) (hj : Num Γ j)
    (ha : Word Γ a) (hb : Word Γ b) (hk : Num Γ k) (hx : Num Γ x) :
    Num Γ (fun z => bridge (s z) (i z) (j z) (a z) (b z) (k z) (x z)) :=
  Num.iteEq hk hi (delta_num hs ha hb hx) (Num.iteEq hk hj
    (inverse_num hs (f := fun z => delta (s z) (a z) (b z))
      (delta_num hs.lift ha.lift hb.lift (Num.index Γ)) hx) hx)

theorem exchangeRow_word (hs : Num Γ s) (hq : Num Γ q) (hi : Num Γ i) (hj : Num Γ j)
    (ha : Word Γ a) (hb : Word Γ b) :
    Word Γ (fun z => exchangeRow (s z) (q z) (i z) (j z) (a z) (b z)) := by
  have outer := swap_num hi.lift hj.lift (Num.index Γ)
  have base := bridge_num hs.lift.lift hi.lift.lift hj.lift.lift ha.lift.lift hb.lift.lift
    outer.lift (Num.index Γ.bind)
  exact emit_word (o := fun z => swap (i z) (j z))
    (b := fun z => bridge (s z) (i z) (j z) (a z) (b z)) hs hq outer base

end GI.RAM.First.Blocks
