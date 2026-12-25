module

public import GIReduce.Table.Fixed.Meter

@[expose] public section

/-!
# Price of inspecting one parent pair and one complete parent matrix

A nonabelian layer creates no smaller-series calls at individual pairs.
An abelian layer pays the complete recursive bill once per target lift.
-/

namespace GI.Tables.Fixed.Factor

open GI.Faithful GI.ChiefStep GI.Tables.Fixed.Cost GI.Tables.PrimitiveCost

variable {G H : Type} [Group G] [Group H] {s d n i c : ℕ}
    {R : Numbered d s G} (S : Scope R H) {r : Rates} (t : Tables.Input G) (hd : 1 ≤ d)
    (M : Merge r d) {K U : Subgroup H} [K.Normal] [U.Normal] (f : Replies R r t)
    (A : Factor s K U) (next : Solver R r t U)
    (hm : M.Priced) (ih : Metered t f i c next)
    (hnarrow : ¬ IsMulCommutative (sectionGroup K U) → ShortPower K U (t.measure R))
    (hr : radix K U ≤ t.measure R ^ 4)
    (ρ : RightAction H (Fin n)) (hb : K ≤ ρ.toPerm.ker)
    (z : Cells H n) (hn : n ≤ t.measure R ^ 4) (hz : SmallCells s z)

include hm ih hnarrow hr hn hz in
theorem visit_price (a : Fin (A.orbits ρ).count) (u : H) :
    let m := radix K U
    let x := L R r t ^ 32 + m * charge (L R r t) m i c
    Query.Within (fun q => q.val.measure R) f (A.visit S t hd M next ρ hb z a u)
      (bill R r t x) := by
  let := A.membership S
  dsimp only
  unfold visit
  split
  · rename_i h
    let l := A.lifts S
    have he : radix K U = l.reps.length := by rw [radix, ite_eq_left h, l.length]
    rw [he] at hr ⊢
    let q := bill R r t (charge (L R r t) l.reps.length i c)
    have hi := (A.orbits ρ).abelian_within S r t hd l a z u (next l.action l.kernel) f
      (q := q) (Nat.pow_le_pow_left (packet R t r 0) _) hz
      (fun y hy => ih l.action l.kernel y l.positive hr hy)
    have hu := Cost.abelian R r t hn hr q.work
    exact Charges.raise hi hu.1 hu.2 le_rfl
  · rename_i h
    have hi := hm S t A h ρ hb a u z f hn (hnarrow h) hz
    have h₂ := two R t r 0
    have hu : L R r t ≤ L R r t ^ 32 + radix K U * charge (L R r t) (radix K U) i c :=
      le_trans (Nat.le_self_pow (by decide : 32 ≠ 0) _) (Nat.le_add_right _ _)
    rw [Query.Within, Query.localCost_bind, Query.localCost, Nat.add_zero,
      Query.requests_bind, Query.requests, List.append_nil]
    exact Charges.raise hi ((work R t r 0).trans hu) ((calls R t r 0).trans hu)
      ((bits R t r 0).trans (Nat.le_self_pow (by decide : 13 ≠ 0) _))

include hm ih hnarrow hr hn hz in
theorem advance_price :
    let p := A.orbits ρ
    let m := radix K U
    let x := p.count ^ 2 * (L R r t ^ 33 + m * charge (L R r t) m i c)
    Query.Within (fun q => q.val.measure R) f (p.advance S (A.visit S t hd M next ρ hb z))
      (bill R r t x) := by
  let p := A.orbits ρ
  let m := radix K U
  let y := m * charge (L R r t) m i c
  have hv := p.advance_within S (A.visit S t hd M next ρ hb z) f
    (q := bill R r t (L R r t ^ 32 + y))
    (A.visit_price S t hd M f next hm ih hnarrow hr ρ hb z hn hz)
  have hg := Cost.guard R r t (p.count_le.trans hn)
  have h₂ := two R t r 0
  apply Charges.raise hv _ _ le_rfl
  · apply Nat.mul_le_mul_left
    change _ + (L R r t ^ 32 + y) ≤ _
    rw [← Nat.add_assoc]
    exact Nat.add_le_add_right (Size.add h₂ hg le_rfl) _
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Size.up h₂ le_rfl (by decide : 32 ≤ 33)) _)

end GI.Tables.Fixed.Factor
