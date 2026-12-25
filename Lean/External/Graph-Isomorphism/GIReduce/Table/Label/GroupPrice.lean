module

public import GIReduce.Table.Label.Price

@[expose] public section

/-!
# Paying for the intermediate-subgroup step

The lower calls partition the two lists into nonempty fibers. The
higher call runs on representatives only. Each of these two stages
therefore pays for at most one copy of the original table volume.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

variable {G H I J : Type} [Group G] [Group H] {s d W : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G} {M N K : Subgroup H}
    (S : Scope R H) (h : Scale R r t W) (n : Name N)
    (L : Side H I) (B : Side H J)

include h in
theorem group_setup (hn : n.gens.length ≤ W) (hl : L.rows.length ≤ W) (hb : B.rows.length ≤ W) :
    groupUnits n L B s * t.measure R ^ r.operation ≤ W ^ 18 := by
  have ht := Size.plus h.two (Size.add h.two (Size.one hl) (Size.one hb)) (Size.one h.one)
  have hs := Nat.pow_le_pow_left ht 4
  rw [← Nat.pow_mul] at hs
  have hu := Size.add h.two (Size.one hn) (Size.one h.one)
  exact Size.mul (Size.mul (Size.mul hs hu) h.gens) (Size.one h.operation)

variable [DecidableEq I] [DecidableEq J] (low high : Worker R r t H I J)
    (f : Replies R r t) (le : M ≤ N) (a : Scheme H M N) (b : Scheme H N K)

include h in
theorem groupStep_priced (hn : n.gens.length ≤ W) (hc : Worker.CompactAnswers f low)
    (ha : Worker.Priced f low W a) (hb : Worker.Priced f high W b) :
    Worker.Priced f (groupStep S n low high) W (.group n le a b) := by
  intro L B c hl hr hz
  let := n.member S
  have hu := group_setup h n L B hn (L.original_bound _ hl) (B.original_bound _ hr)
  have h₀ := (Size.up h.two hu (by decide : 18 ≤ 34)).trans (price_one W (L.volume_pos B))
  rw [Scheme.expansion] at hl hr
  let cells := fun i j => low (L.fiber N i) (B.fiber N j) c
  have h₁ := tabulate_weighted (L.groups N) (B.groups N) cells f
    (C := a.nodes * W ^ 34) (bits := W ^ 26)
    (fun p => (L.fiber N p.1).volume (B.fiber N p.2)) (fun i _ j _ => ha _ _ _
      ((Nat.mul_le_mul (L.fiber_count N i) (le_max_left _ _)).trans hl)
      ((Nat.mul_le_mul (B.fiber_count N j) (le_max_left _ _)).trans hr) hz)
  have h₂ := hb (L.groups N) (B.groups N) _
    ((Nat.mul_le_mul (L.group_count N) (le_max_right _ _)).trans hl)
    ((Nat.mul_le_mul (B.group_count N) (le_max_right _ _)).trans hr)
    (tabulate_small (L.groups N) (B.groups N) cells f (fun _ _ _ _ => hc _ _ _))
  have hx := Nat.add_le_add (price_mono W a.nodes (L.fibers_volume B N))
    (price_mono W b.nodes (L.grouped_volume B N))
  rw [Scheme.nodes,price_add,price_add]
  apply Charges.raise _ (Nat.add_le_add h₀ hx) (hx.trans (Nat.le_add_left _ _)) le_rfl
  apply Charges.charge
  exact Charges.bind h₁ h₂

end GI.Tables.Label
