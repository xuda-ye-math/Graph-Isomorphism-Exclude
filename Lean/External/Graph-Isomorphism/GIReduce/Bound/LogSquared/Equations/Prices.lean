module

public import GIReduce.Bound.LogSquared.Equations.Combine

@[expose] public section

/-!
# Polynomial amplification for the projected search and all table entries
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Equations
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Tables
variable {s M n v fee : ℕ}

theorem work_power (hn : 2 ≤ n) (hs : s ≤ n) (hm : M ≤ n)
    (hf : fee ≤ n) (hw : work ≤ n) (hv : v ≤ n) :
    fee + (scanBound s + total M work v fee) ≤ n^8 := by
  have h₁ := Size.one ((by decide : 1 ≤ 2).trans hn)
  have h₂ := Nat.pow_le_pow_left hs 2
  have ha : scanBound s ≤ n^6 := Size.plus hn h₂ (Size.mul h₂ (Size.plus hn h₂ h₁))
  have hb : total M work v fee ≤ n^5 := Size.plus hn (Size.one hw)
    (Size.plus hn (Size.mul (Nat.pow_le_pow_left hm 2) (Size.one hw))
      (Size.plus hn (Size.one hf) (Size.one hv)))
  exact Size.plus hn (Size.one hf) (Size.plus hn ha hb)

theorem calls_power (hn : 2 ≤ n) (hm : M ≤ n) (hc : calls ≤ n) (hv : v ≤ n) :
    count M calls v ≤ n^5 :=
  Size.plus hn (Size.one hc)
    (Size.plus hn (Size.mul (Nat.pow_le_pow_left hm 2) (Size.one hc)) (Size.one hv))

def ceiling (w m t : ℕ) := max (w+2) (max m t)

theorem at_limit (j : Internal d) {x y : ℕ} (h : x ≤ y) : Cost.limit j x ≤ Cost.limit j y :=
  Nat.pow_le_pow_right (Nat.mul_pos (by omega)
    ((by decide : 0 < 16).trans_le j.min_measure)) h

theorem room_at_limit (j : Internal d) (hr : tablePower e ≤ w) (m t : ℕ) :
    2 ≤ Cost.limit j (ceiling w m t) ∧ rowsBound j e ≤ Cost.limit j (ceiling w m t) := by
  obtain ⟨h₁,h₂⟩ := Hierarchy.base j w (max m t)
  exact ⟨(by decide : 2 ≤ 4).trans h₁,(Nat.le_self_pow (by decide : 14 ≠ 0) _).trans
    ((rows_fit j hr).trans h₂)⟩

theorem degree_le_rows (hg : g.measure ≤ Cost.extent j e ^ 10) (F : Frame g) :
    F.degree ≤ rowsBound j e :=
  F.degree_le.trans (g.degree_le_measure.trans (hg.trans
    (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le
      (j.min_measure.trans (Cost.room j e))) (by unfold rowPower; omega))))


end GI.LogSquared.Wide.Equations
end
