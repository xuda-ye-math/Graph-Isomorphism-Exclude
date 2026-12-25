module

public import GIReduce.Table.Fixed.Represented.Branch
public import GIReduce.Table.Fixed.Dual

@[expose] public section

/-!
# Local price of the primitive choice

A small abelian product is needed only for the input that selected
the serial branch. The cost of computing the decision is charged
once and covered by its own group-only price assumption.
-/

namespace GI.Tables.Fixed.Represented

open GI.Faithful GI.Bound

variable {G : Type} [Group G] {s d k c : ℕ}
    (R : Numbered d s G) (t : Tables.Input G) (r : Rates)

def W (k c : ℕ) := PrimitiveCost.B R t (base r k) c ^ 35

theorem two (k c : ℕ) : 2 ≤ W R t r k c :=
  (PrimitiveCost.two R t (base r k) c).trans (Nat.le_self_pow (by decide) _)

theorem core (k c : ℕ) :
    Power.W R (Power.searchRates r k) t (k + 3) ^ 63 ≤ W R t r k c := by
  have he := PrimitiveCost.work R t (base r k) c
  change (PrimitiveCost.power (Power.scale (Power.searchRates r k) (k + 3)) 63).eval _ _ ≤ _ at he
  rw [PrimitiveCost.power_eval] at he
  exact he.trans (Nat.le_self_pow (by decide) _)

theorem small (k c : ℕ) :
    PrimitiveCost.B R t (Power.searchRates r k) 0 ≤ W R t r k c :=
  (Power.small R (Power.searchRates r k) t (k + 3)).trans
    ((Nat.le_self_pow (by decide) _).trans (core R t r k c))

variable {R t r} (I : Search d k) (C : Chooser d k c) (M : Merge r d) (hd : 1 ≤ d)
    (x : Residual R t k) (f : Replies R (base r k) t)

theorem serial_mass (y : ImageTask d k) (D : Chain y.P y.b ⊥)
    (h : abelianOrder y.P ≤ y.N ^ (k + 4)) : D.sizes.prod ≤ y.N ^ (k + 3 + 1) := by
  rw [← D.ascending_prod, D.ascending.abelianOrder_eq]
  exact h

theorem affine_within (F : First (task x).image) (h : IsMulCommutative F.U)
    (u : Decision (task x).image c) (hi : I.Priced r)
    (hm : M.Priced) (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (affine I M hd x F h u)
      ⟨W R t r k c ^ 43,W R t r k c ^ 41,W R t r k c ^ 26⟩ := by
  cases u with
  | serial hu =>
    have ha := serial_mass (task x).image ((Power.upper I r).series _ F h) hu
    have hp := Power.upper_priced_at I hi _ F h ha
    have he := Power.affine_within_at (Power.upper I r) (k + 3) (Power.merge M k)
      hd x f F h hp ha (Power.merge_priced M hm) hc
    have h₂ := Power.two R (Power.searchRates r k) t (k + 3)
    have hh := core R t r k c
    apply Charges.raise he
    · exact (Size.plus h₂ le_rfl le_rfl).trans (hh.trans (Nat.le_self_pow (by decide) _))
    · exact (Size.up h₂ le_rfl (by decide : 61 ≤ 63)).trans (hh.trans (Nat.le_self_pow (by decide) _))
    · exact (Size.up h₂ le_rfl (by decide : 13 ≤ 63)).trans (hh.trans (Nat.le_self_pow (by decide) _))
  | represented z hz => exact table_within (base r k) hd x z hz f hc

theorem select_within (F : First (task x).image) (hi : I.Priced r) (hp : C.Priced r)
    (hm : M.Priced) (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (select I C M hd x F)
      ⟨W R t r k c ^ 44,W R t r k c ^ 41,W R t r k c ^ 26⟩ := by
  have hl := small R t r k c
  have hw := (PrimitiveCost.work R t _ _).trans hl
  unfold select
  split
  · rename_i h
    have he := affine_within I M hd x f F h (C.choose _ F h).1 hi hm hc
    have h' : C.Priced (Power.searchRates r k) :=
      C.priced_widen _ (C.priced_widen _ hp)
    have hu := Size.one ((h' _ F h).trans hw)
    exact Charges.raise (Charges.charge _ he) (Size.plus (two R t r k c) hu le_rfl) le_rfl le_rfl
  · rename_i h
    have he := Direct.solve_within (Power.merge M k) x F h
      (Power.induced R _ t _ (Power.here R t _) f) (Power.merge_priced M hm) hc
    have hu := Power.resize_within R _ t _ (Power.here R t _) _ f (fun _ => le_rfl) he
    exact Charges.raise hu (hw.trans (Nat.le_self_pow (by decide) _))
      (((PrimitiveCost.calls R t _ _).trans hl).trans (Nat.le_self_pow (by decide) _))
      (((PrimitiveCost.bits R t _ _).trans hl).trans (Nat.le_self_pow (by decide) _))

theorem setup (J : Finder d k) (u : ℕ)
    (hl : PrimitiveCost.B R t r 0 ≤ u) (h₂ : 2 ≤ u) (hh : J.Priced r) :
    (J.choose (task x).image).2 + Socle.setup x * t.measure R ^ r.operation ≤ u ^ 14 := by
  have hw := (PrimitiveCost.work R t _ _).trans hl
  have ho := (PrimitiveCost.op R t _ _).trans hl
  have hn := (PrimitiveCost.packet R t _ _).trans hl
  have hfee := Size.mul ((Socle.setup_bound x).trans (Nat.pow_le_pow_left hn 12)) (Size.one ho)
  exact Size.plus h₂ (Size.one ((hh (task x).image).trans hw)) hfee

theorem expand_within (hi : I.Priced r) (hp : C.Priced r)
    (hm : M.Priced) (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (expand I C M hd x)
      ⟨W R t r k c ^ 45,W R t r k c ^ 41,W R t r k c ^ 26⟩ := by
  have h₂ := two R t r k c
  have hu := setup x (I.splitter r).finder _ (small R t r k c) h₂
    ((I.splitter r).finder_price _ (I.priced r hi))
  have he := select_within I C M hd x f ((I.splitter r).finder.choose (task x).image).1 hi hp hm hc
  unfold expand
  apply Charges.raise (Charges.charge _ he) _ le_rfl le_rfl
  exact Size.add h₂ (Size.up h₂ hu (by decide)) le_rfl

theorem reprice_priced (a : Prices) (p : PrimitiveService r d k)
    (hp : ∀ {G : Type} [Group G] {s : ℕ}
      (R : Numbered d s G) (t : Tables.Input G) (x : Residual R t k)
      (f : Replies R r t), SmallCells s x.c →
      Query.Within (fun q => q.val.measure R) f (p.expand R t x)
        ({r with localPrice := a}.limits (Scales.mk d) (t.measure R))) :
    (reprice a p).Priced := hp

theorem primitive_priced (hi : I.Priced r) (hp : C.Priced r) (hm : M.Priced) :
    (primitive I C M hd).Priced := by
  apply reprice_priced (prices r k c) (raw I C M hd)
  intro G _ s R t x f hc
  simp only [prices,scale,Rates.limits,PrimitiveCost.power_eval]
  exact expand_within I C M hd x f hi hp hm hc

end GI.Tables.Fixed.Represented
