module

public import GIReduce.Table.Quartic.Assemble
public import GIReduce.Table.Fixed.Prefix.PrimitivePrice

@[expose] public section

/-!
# Primitive table service by simultaneous listed coordinates

The only preliminary group search is the radical decomposition and
the refinement below its base. All outgoing questions are resized to
the original packet and all successful answers are restored there.
-/

namespace GI.Tables.Fixed.Quartic

open GI.Faithful GI.Bound

variable {G : Type} [Group G] {d s : ℕ}
    {R : Numbered d s G} {t : Tables.Input G}

def innerRates (r : Rates) (d : ℕ) := Prefix.rates (baseRates r d) (exponent d)

abbrev finalRates (r : Rates) (d : ℕ) := Power.rates (innerRates r d) 13

variable (r : Rates) (hd : 5 ≤ d) (x : Residual R t 10)

def traverse (P : Prepared (task x).image) :
    Cmd (Power.presentation R t 13) (innerRates r d) t (Answer x.acting) :=
  assemble (x := (task x).image) (task x).projection (Power.scope x.scope t 13)
    (baseRates r d) t hd P.z P.path x.action (task x).low_eq.le x.restricted

def setup (P : Prepared (task x).image) :=
  P.price + Socle.setup x * t.measure R ^ r.operation +
    (t.measure (Power.presentation R t 13) ^ 2 * t.measure R ^ r.operation +
      t.measure R ^ (12 + r.operation))

def expand : One.Dialogue (finalRates r d) R t :=
  let P := prepare r (task x).image
  .charge (setup r x P)
    ((Power.resize R (innerRates r d) t 13 (Power.size R t 13) (traverse r hd x P)).bind
      fun a => .done (x.restore a))

variable (f : Replies R (finalRates r d) t)

theorem expand_correct (hc : Compatible x.source (entries x.c))
    (hv : Orbit.Valid f (expand r hd x)) :
    Exact ((expand r hd x).run f) x.solutions ∧ Compact s ((expand r hd x).run f) := by
  let P := prepare r (task x).image
  let f' := Power.induced R (innerRates r d) t 13 (Power.size R t 13) f
  dsimp only [Orbit.Valid,expand,Query.requests] at hv
  rw [Query.requests_bind,Query.requests,List.append_nil] at hv
  dsimp only [expand,Query.run]
  rw [Query.run_bind,Query.run,Power.resize_run]
  exact ⟨x.restore_exact hc (assemble_sound (x := (task x).image) (task x).projection
    (Power.scope x.scope t 13) (baseRates r d) t hd P.z P.path f'
    x.action (task x).low_eq.le x.restricted (x.compatible hc)
    (Power.resize_valid _ _ _ _ _ _ _ hv)),
    x.restore_small (assemble_compact (x := (task x).image) (task x).projection
      (Power.scope x.scope t 13) (baseRates r d) t hd P.z P.path f'
      x.action (task x).low_eq.le x.restricted)⟩

include hd in
theorem setup_bound : setup r x (prepare r (task x).image) ≤
    Power.W R (innerRates r d) t 13 ^ 15 := by
  let a := innerRates r d
  have h₂ := Power.two R a t 13
  have hl := Power.small R a t 13
  have hb := Size.one ((prepare_priced r (task x).image hd).trans
    (Prefix.local_le R t (baseRates r d) (exponent d)))
  have hs := Size.mul ((Socle.setup_bound x).trans
    (Nat.pow_le_pow_left ((PrimitiveCost.packet R t a 0).trans hl) 12))
    (Size.one ((PrimitiveCost.op R t a 0).trans hl))
  have hf := (PrimitiveCost.bound R t a 0 12).trans (Nat.pow_le_pow_left hl 13)
  exact Size.add h₂ (Size.plus h₂ hb hs) (Size.plus h₂ (Power.setup_bound R a t 13) hf)

theorem expand_within (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (expand r hd x)
      ((finalRates r d).limits (Scales.mk d) (t.measure R)) := by
  let a := innerRates r d
  let P := prepare r (task x).image
  let f' := Power.induced R a t 13 (Power.size R t 13) f
  have hN := Power.original R t 13
  have hg := (Represented.gens_length x).trans (Nat.pow_le_pow_left hN 3)
  have hh := Power.fourth R t 13 (Nat.pow_le_pow_left (task x).rows 14)
  have hb := (task x).rows.trans hN
  have he := assemble_price (x := (task x).image) (task x).projection (Power.scope x.scope t 13)
    (baseRates r d) t hd P.z P.path f' hN hg hh x.action (task x).low_eq.le x.restricted
    (x.p.positive _) (hb.trans (Nat.le_self_pow (by decide) _)) (x.restricted_small hc)
  have hu := Power.resize_within R a t 13 (Power.size R t 13) (traverse r hd x P) f
    (Power.question_mono R _) he
  have hl := Power.large R a t 13
  have h₂ := Power.two R a t 13
  have hw := Size.plus h₂ (setup_bound r hd x) (Nat.pow_le_pow_left hl 61)
  dsimp only [expand,Query.Within,Query.localCost,Query.requests]
  rw [Query.localCost_bind,Query.localCost,Nat.add_zero,Query.requests_bind,Query.requests,
    List.append_nil]
  simp only [finalRates,Power.rates,Rates.limits,PrimitiveCost.power_eval]
  exact ⟨(Nat.add_le_add_left hu.1 _).trans (Size.up h₂ hw (by decide : 62 ≤ 63)),
    hu.2.1.trans (Nat.pow_le_pow_left hl 61),
    fun q hq => (hu.2.2 q hq).trans (Nat.pow_le_pow_left hl 13)⟩

def service : PrimitiveService (finalRates r d) d 10 where
  expand _ _ x := expand r hd x

theorem service_correct : (service r hd).Correct :=
  fun _ _ x f hv h => expand_correct r hd x f hv.1 h

theorem service_priced : (service r hd).Priced :=
  fun _ _ x f hc => expand_within r hd x f hc

def tableRates (r : Rates) (d : ℕ) := PrimitiveCost.rates (finalRates r d) 10

def tables : Tables.Reduction (tableRates r d) d :=
  (service r hd).reduction (by omega)

theorem tables_correct : (tables r hd).Correct :=
  (service r hd).reduction_correct _ (service_correct r hd)

theorem tables_priced : (tables r hd).Priced :=
  (service r hd).reduction_priced _ (service_priced r hd)

end GI.Tables.Fixed.Quartic
