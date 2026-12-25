module

public import GIReduce.Table.Fixed.Merge.Dispatch

@[expose] public section

/-!
# The cap and the local merge budget

One common scale dominates the packet, operation fee, image cap and
large-case prices. Only the listed branch pays for an image traversal.
The unrestricted exact implementation is not assigned this price.
-/

namespace GI.Tables.Fixed.Large

open GI.Faithful GI.Bound GI.Tables.PrimitiveCost

def rates (r : Rates) (k : ℕ) : Rates :=
  {r with localPrice := ⟨power (scale r k) 68, power (scale r k) 7, power (scale r k) 65⟩}

variable {G H : Type} [Group G] [Group H] {s d k : ℕ} {r : Rates}
    {R : Numbered d s G} (M : Large r d k) (hd : 1 ≤ d)
    (S : Scope R H) (t : Tables.Input G) (x : Job s H)
    (f : Replies R r t) (hn : x.n ≤ t.measure R ^ 4)

include hn

theorem setup (r : Rates) (k : ℕ) :
    x.setupUnits S * t.measure R ^ r.operation ≤ B R t r k ^ 10 := by
  have h := two R t r k
  have ht := t.header R
  have hs := Nat.pow_le_pow_left ((show s ≤ t.measure R by omega).trans (packet R t r k)) 2
  have h₁ := Size.one (show 1 ≤ B R t r k by omega)
  have hn' := hn.trans (Nat.pow_le_pow_left (packet R t r k) 4)
  have hq := (x.p.count_le x.a).trans hn'
  have hm := x.p.parent_count.trans hn'
  have ha := Size.mul hm (Size.mul (Size.one h) (S.length.trans hs))
  have hb := Size.mul (Size.plus h hq h₁) (Size.plus h hs h₁)
  exact Size.mul (Size.plus h ha hb) (Size.one (op R t r k))

theorem listed (ho : x.order S ≤ limit R t k) (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (x.listing S t hd r)
      ⟨B R t r k ^ 25, B R t r k ^ 6, B R t r k ^ 13⟩ := by
  have h := two R t r k
  have ht := t.header R
  have hs := Nat.pow_le_pow_left ((show s ≤ t.measure R by omega).trans (packet R t r k)) 2
  have h₁ := Size.one (show 1 ≤ B R t r k by omega)
  have hv := ho.trans (cap R t r k)
  have hn' := hn.trans (Nat.pow_le_pow_left (packet R t r k) 4)
  have ha := Size.plus h hn' (Size.one h)
  have hb := Size.plus h hs h₁
  have hf := Size.one (op R t r k)
  have he := Size.mul (Size.mul (Size.one hv) hb) hf
  have hi := Size.plus h (Size.mul (Size.mul ha hb) hf)
    (Size.mul ha (bound R t r k 15))
  have hl := Size.plus h he (Size.mul (Size.one hv) hi)
  have hg := Size.up h ((x.gens_bound S).trans hs) (by decide : 2 ≤ 3)
  have hw := Size.mul (PrimitiveCost.reserve h hv hg) hf
  apply Charges.raise (x.listing_within S t hd f hc)
  · exact Size.plus h hw hl
  · exact Size.mul (Size.one hv) (Size.plus h hn' h₁)
  · exact Nat.pow_le_pow_left (packet R t r k) 13

theorem dispatch_within (hm : M.Priced) (hp : Factor.ShortPower x.B x.U (t.measure R))
    (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (M.dispatch hd S t x)
      ((rates r k).limits (Scales.mk d) (t.measure R)) := by
  have h := two R t r k
  simp only [Large.rates, Rates.limits, power_eval]
  unfold dispatch
  split
  · apply Charges.raise (S.short_within r t x.p x.a x.c x.u _ hn f hc)
    · exact bound R t r k 67
    · exact Nat.one_le_pow 7 (B R t r k) (by omega)
    · exact Nat.pow_le_pow_left (packet R t r k) _
  have hu := setup S t x hn r k
  have he := Size.add h (Size.up h hu (by decide : 10 ≤ 67))
    (le_refl (B R t r k ^ 67))
  apply Charges.raise _ he le_rfl le_rfl
  apply Charges.charge
  split
  · apply Charges.raise (listed hd S t x f hn ‹_› hc)
    · exact Nat.pow_le_pow_right (by omega) (by decide)
    · exact Nat.pow_le_pow_right (by omega) (by decide)
    · exact Nat.pow_le_pow_right (by omega) (by decide)
  · apply Charges.raise (hm S t x _ f hn hp hc)
    · exact Size.up h (Size.one (work R t r k)) (by decide)
    · exact Size.up h (Size.one (calls R t r k)) (by decide)
    · exact Size.up h (Size.one (bits R t r k)) (by decide)

omit hn in
def merge : Merge (rates r k) d where
  call := by
    intro G H _ _ s n R S t B U _ _ A hn ρ hb a u c
    exact M.dispatch hd S t (Job.ofFactor A hn ρ hb a u c)

omit hn in
theorem merge_correct (hm : M.Correct) : (M.merge hd).Correct := by
  intro G H _ _ s n R S t B U _ _ A hn ρ hb a u c f hc h
  exact M.dispatch_exact hd S t (Job.ofFactor A hn ρ hb a u c) hm f hc h

omit hn in
theorem merge_priced (hm : M.Priced) : (M.merge hd).Priced := by
  intro G H _ _ s n R S t B U _ _ A hn ρ hb a u c f hsize hp hc
  exact M.dispatch_within hd S t (Job.ofFactor A hn ρ hb a u c) f hsize hm hp hc

end GI.Tables.Fixed.Large
