module

public import GIReduce.Table.Quartic.Labels
public import GIReduce.Table.Fixed.Prefix.Scale
public import GIReduce.Table.Label.InducedPrice

@[expose] public section

/-!
# One upper solver for all primitive images

The point action and its local enumeration policy are independent of
the table. The induced-action solver retains the original ambient group
and its cosets. Every row action above the radical uses this same solver.
-/

namespace GI.Tables.Fixed.Quartic

open GI.Faithful GI.Tables.Label GI.Tables.Fixed.Cost

variable {G H : Type} [Group G] [Group H] {d s k n : ℕ}
    {x : ImageTask d k} {R : Numbered d s G}
    (D : Projection d s x.b H x.P) (S : Scope R H) (r : Rates) (t : Tables.Input G)
    (hd : 5 ≤ d) (z : Radical.Done x (exponent d))

def upper : Prefix.At D R (Prefix.rates r (exponent d)) t z.base :=
  fun τ hb c => .charge (Prefix.W R t r (exponent d) ^ 20)
    (Label.Orbit.solve S r t (by omega) τ (Labels.rows hd z) (Labels.policy hd z D)
      ((Labels.kernel hd z D).le.trans hb) c)

variable (f : Replies R (Prefix.rates r (exponent d)) t)

theorem upper_sound : Sound t f (upper D S r t hd z) := by
  intro m τ hb c hc hv
  exact Label.Orbit.solve_exact S r t (by omega) τ (Labels.rows hd z) (Labels.policy hd z D)
    ((Labels.kernel hd z D).le.trans hb) c f hc hv

theorem upper_compact : Compressed t f (upper D S r t hd z) := by
  intro m τ hb c
  exact Label.Orbit.solve_compact S r t (by omega) τ (Labels.rows hd z) (Labels.policy hd z D)
    ((Labels.kernel hd z D).le.trans hb) c f

variable (hN : x.N ≤ t.measure R) (hg : S.gens.length ≤ t.measure R ^ 3)

include hN in
theorem area_bound :
    allowance (Labels.marks hd z).m (width d) ≤ Prefix.W R t r (exponent d) := by
  have hm := (Labels.clusters hd z).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (x.rows.trans hN))) _)
  have hn := t.min_measure R
  have h := Radical.area hn (show 1 ≤ t.measure R ^ 4 from Nat.one_le_pow _ _ (by omega))
    hm (Radical.narrow_le (d := d) (a := exponent d))
  apply le_trans _ (h.trans (Prefix.bounds R t r (exponent d)).2.2.1)
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (le_max_left _ _)) _)

include hN hg in
theorem label_bound (hn : n ≤ t.measure R ^ 4) :
    Label.Orbit.basis S r t ((width d + 1) * (Labels.marks hd z).n) n *
      allowance (Labels.marks hd z).m (width d) ≤ Prefix.W R t r (exponent d) ^ 7 := by
  let W := Prefix.W R t r (exponent d)
  have ⟨hs,hp,_⟩ := Prefix.bounds R t r (exponent d)
  have h₂ : 2 ≤ W := (PrimitiveCost.two R t r 0).trans hs
  have hm : (Labels.marks hd z).n ≤ W := (Labels.degree hd z).trans
    ((Radical.points (t.min_measure R) (x.rows.trans hN)).trans hp)
  have ha := area_bound r t hd z hN
  have hw : width d + 1 ≤ W := (Binary.succ_le_pow _).trans (allowance_local.trans ha)
  have hi := Prefix.orbit_bound t r (exponent d) S hn hg hm
  have hu := Size.mul (Size.one hw) (Size.one hm)
  have hb : Label.Orbit.basis S r t ((width d + 1) * (Labels.marks hd z).n) n ≤ W ^ 6 := by
    apply le_trans _ (Size.plus h₂ hi hu)
    unfold Label.Orbit.basis
    omega
  exact Size.mul hb (Size.one ha)

include hN hg in
theorem upper_metered : Metered t f 0 1 (upper D S r t hd z) := by
  intro n τ hb c hpos hn hc
  have he := Label.Orbit.solve_within S r t (by omega) τ (Labels.rows hd z)
    (Labels.policy hd z D) ((Labels.kernel hd z D).le.trans hb) c f
    (label_bound S r t hd z hN hg hn) hc
  rw [← pow_mul,← pow_mul,← pow_mul] at he
  have h₂ := (PrimitiveCost.two R t r 0).trans (Prefix.bounds R t r (exponent d)).1
  have h := Prefix.reserve R t r (exponent d)
  have ha := Nat.pow_le_pow_left h 34
  have hb := Nat.pow_le_pow_left h 13
  rw [← pow_mul] at ha hb
  apply Charges.raise (Charges.charge _ he)
  · exact ((Size.up h₂ (Size.plus h₂ le_rfl le_rfl) (by decide)).trans ha).trans
      (charge_start hpos)
  · exact ((Size.up h₂ le_rfl (by decide)).trans ha).trans (charge_start hpos)
  exact (Size.up h₂ le_rfl (by decide)).trans hb

end GI.Tables.Fixed.Quartic
