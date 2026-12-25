module

public import Isomorphism.Enumeration.Tables.Labels
public import GIReduce.Table.Fixed.Prefix.Scale
public import GIReduce.Table.Label.InducedPrice
public import GIReduce.Table.Quartic.Lower
public import GIReduce.Table.Fixed.Prefix.PrimitivePrice

@[expose] public section

/-!
# One upper solver for all primitive images

The point action and its local enumeration policy are independent of
the table. The induced-action solver retains the original ambient group
and its cosets. Every row action above the radical uses this same solver.
-/

namespace GI.Tables.Fixed.Enumeration

variable (main : GI.CFSG.Factors)

open GI.Faithful GI.Tables.Label GI.Tables.Fixed.Cost

variable {G H : Type} [Group G] [Group H] {d s k n : ℕ}
    {x : ImageTask d k} {R : Numbered d s G}
    (D : Projection d s x.b H x.P) (S : Scope R H) (r : Rates) (t : Tables.Input G)
    (hd : 5 ≤ d) (z : Radical.Done x (exponent d))

def upper : Prefix.At D R (Prefix.rates r (exponent d)) t z.base :=
  fun τ hb c => .charge (Prefix.W R t r (exponent d) ^ 20)
    (Label.Orbit.solve S r t (by omega) τ (Labels.rows hd z) (Labels.policy hd z D main)
      ((Labels.kernel hd z D).le.trans hb) c)

variable (f : Replies R (Prefix.rates r (exponent d)) t)

theorem upper_sound : Sound t f (upper main D S r t hd z) := by
  intro m τ hb c hc hv
  exact Label.Orbit.solve_exact S r t (by omega) τ (Labels.rows hd z) (Labels.policy hd z D main)
    ((Labels.kernel hd z D).le.trans hb) c f hc hv

theorem upper_compact : Compressed t f (upper main D S r t hd z) := by
  intro m τ hb c
  exact Label.Orbit.solve_compact S r t (by omega) τ (Labels.rows hd z) (Labels.policy hd z D main)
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
theorem upper_metered : Metered t f 0 1 (upper main D S r t hd z) := by
  intro n τ hb c hpos hn hc
  have he := Label.Orbit.solve_within S r t (by omega) τ (Labels.rows hd z)
    (Labels.policy hd z D main) ((Labels.kernel hd z D).le.trans hb) c f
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

end GI.Tables.Fixed.Enumeration

/-!
# Combining the solvable interval with the listed solver

An empty interval passes the row action directly to the quotient solver.
A strict interval lifts the abelian steps through the original projection.
-/

namespace GI.Tables.Fixed.Enumeration

variable (main : GI.CFSG.Factors)

open GI.Tables.Fixed.Quartic (lower lower_sound lower_compact lower_within)
open GI.Faithful GI.Tables.Fixed.Cost

variable {G H : Type} [Group G] [Group H] {d s k n : ℕ}
    {x : ImageTask d k} {R : Numbered d s G}
    (D : Projection d s x.b H x.P) (S : Scope R H) (r : Rates) (t : Tables.Input G)
    (hd : 5 ≤ d) (z : Radical.Done x (exponent d)) (path : Interval x z.base)

def assemble : Prefix.At D R (Prefix.rates r (exponent d)) t (Node.bot x) :=
  match path with
  | .empty h => fun τ hb c =>
    upper main D S r t hd z τ ((Subgroup.comap_mono h).trans hb) c
  | .nonempty T => lower D S t (by omega) T z.solvable (upper main D S r t hd z)

variable (f : Replies R (Prefix.rates r (exponent d)) t)

theorem assemble_sound : Sound t f (assemble main D S r t hd z path) := by
  cases path with
  | empty h =>
    intro m τ hb c
    exact upper_sound main D S r t hd z f τ ((Subgroup.comap_mono h).trans hb) c
  | nonempty T =>
    exact lower_sound D S t (by omega) T z.solvable _ f (upper_sound main D S r t hd z f)

theorem assemble_compact : Compressed t f (assemble main D S r t hd z path) := by
  cases path with
  | empty h =>
    intro m τ hb c
    exact upper_compact main D S r t hd z f τ ((Subgroup.comap_mono h).trans hb) c
  | nonempty T =>
    exact lower_compact D S t (by omega) T z.solvable _ f (upper_compact main D S r t hd z f)

theorem assemble_price (hN : x.N ≤ t.measure R) (hg : S.gens.length ≤ t.measure R ^ 3)
    (hh : x.b ^ 14 ≤ t.measure R ^ 4) (ρ : RightAction H (Fin n))
    (hk : (Node.bot x).group.comap D.project ≤ ρ.toPerm.ker)
    (c : Cells H n) (hpos : 1 ≤ n) (hn : n ≤ t.measure R ^ 4) (hc : SmallCells s c) :
    Query.Within (fun q => q.val.measure R) f (assemble main D S r t hd z path ρ hk c)
      (bill R (Prefix.rates r (exponent d)) t (L R (Prefix.rates r (exponent d)) t ^ 61)) := by
  have hu : Metered t f 0 1 (upper main D S r t hd z) := upper_metered main D S r t hd z f hN hg
  cases path with
  | empty h =>
    let r' := Prefix.rates r (exponent d)
    have h₂ : 2 ≤ L R r' t := PrimitiveCost.two R t r' 0
    have hs := Nat.pow_le_pow_left (Cost.rows R r' t hn) 2
    rw [← Nat.pow_mul] at hs
    have hw : charge (L R r' t) n 0 1 ≤ L R r' t ^ 61 := by
      rw [charge,Nat.one_mul]
      exact Size.up h₂ (Size.mul hs (le_refl (L R r' t ^ 34))) (by decide)
    exact Charges.raise (hu ρ ((Subgroup.comap_mono h).trans hk) c hpos hn hc) hw hw le_rfl
  | nonempty T =>
    exact lower_within D S t (by omega) T z.solvable _ f (z.toState.small_uniform.trans hh)
      (x.rows.trans hN) hu ρ hk c hpos hn hc

end GI.Tables.Fixed.Enumeration

/-!
# Primitive table service by simultaneous listed coordinates

The only preliminary group search is the radical decomposition and
the refinement below its base. All outgoing questions are resized to
the original packet and all successful answers are restored there.
-/

namespace GI.Tables.Fixed.Enumeration

variable (main : GI.CFSG.Factors)

open GI.Faithful GI.Bound

variable {G : Type} [Group G] {d s : ℕ}
    {R : Numbered d s G} {t : Tables.Input G}

def innerRates (r : Rates) (d : ℕ) := Prefix.rates (baseRates r d) (exponent d)

abbrev finalRates (r : Rates) (d : ℕ) := Power.rates (innerRates r d) 13

variable (r : Rates) (hd : 5 ≤ d) (x : Residual R t 10)

def traverse (P : Prepared (task x).image) :
    Cmd (Power.presentation R t 13) (innerRates r d) t (Answer x.acting) :=
  assemble main (x := (task x).image) (task x).projection (Power.scope x.scope t 13)
    (baseRates r d) t hd P.z P.path x.action (task x).low_eq.le x.restricted

def setup (P : Prepared (task x).image) :=
  P.price + Socle.setup x * t.measure R ^ r.operation +
    (t.measure (Power.presentation R t 13) ^ 2 * t.measure R ^ r.operation +
      t.measure R ^ (12 + r.operation))

def expand : One.Dialogue (finalRates r d) R t :=
  let P := prepare r (task x).image
  .charge (setup r x P)
    ((Power.resize R (innerRates r d) t 13 (Power.size R t 13) (traverse main r hd x P)).bind
      fun a => .done (x.restore a))

variable (f : Replies R (finalRates r d) t)

theorem expand_correct (hc : Compatible x.source (entries x.c))
    (hv : Orbit.Valid f (expand main r hd x)) :
    Exact ((expand main r hd x).run f) x.solutions ∧ Compact s ((expand main r hd x).run f) := by
  let P := prepare r (task x).image
  let f' := Power.induced R (innerRates r d) t 13 (Power.size R t 13) f
  dsimp only [Orbit.Valid,expand,Query.requests] at hv
  rw [Query.requests_bind,Query.requests,List.append_nil] at hv
  dsimp only [expand,Query.run]
  rw [Query.run_bind,Query.run,Power.resize_run]
  exact ⟨x.restore_exact hc (assemble_sound main (x := (task x).image) (task x).projection
    (Power.scope x.scope t 13) (baseRates r d) t hd P.z P.path f'
    x.action (task x).low_eq.le x.restricted (x.compatible hc)
    (Power.resize_valid _ _ _ _ _ _ _ hv)),
    x.restore_small (assemble_compact main (x := (task x).image) (task x).projection
      (Power.scope x.scope t 13) (baseRates r d) t hd P.z P.path f'
      x.action (task x).low_eq.le x.restricted)⟩

include hd main in
theorem setup_bound : setup r x (prepare r (task x).image) ≤
    Power.W R (innerRates r d) t 13 ^ 15 := by
  let a := innerRates r d
  have h₂ := Power.two R a t 13
  have hl := Power.small R a t 13
  have hb := Size.one ((prepare_priced r (task x).image main hd).trans
    (Prefix.local_le R t (baseRates r d) (exponent d)))
  have hs := Size.mul ((Socle.setup_bound x).trans
    (Nat.pow_le_pow_left ((PrimitiveCost.packet R t a 0).trans hl) 12))
    (Size.one ((PrimitiveCost.op R t a 0).trans hl))
  have hf := (PrimitiveCost.bound R t a 0 12).trans (Nat.pow_le_pow_left hl 13)
  exact Size.add h₂ (Size.plus h₂ hb hs) (Size.plus h₂ (Power.setup_bound R a t 13) hf)

theorem expand_within (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (expand main r hd x)
      ((finalRates r d).limits (Scales.mk d) (t.measure R)) := by
  let a := innerRates r d
  let P := prepare r (task x).image
  let f' := Power.induced R a t 13 (Power.size R t 13) f
  have hN := Power.original R t 13
  have hg := (Represented.gens_length x).trans (Nat.pow_le_pow_left hN 3)
  have hh := Power.fourth R t 13 (Nat.pow_le_pow_left (task x).rows 14)
  have hb := (task x).rows.trans hN
  have he := assemble_price main (x := (task x).image) (task x).projection (Power.scope x.scope t 13)
    (baseRates r d) t hd P.z P.path f' hN hg hh x.action (task x).low_eq.le x.restricted
    (x.p.positive _) (hb.trans (Nat.le_self_pow (by decide) _)) (x.restricted_small hc)
  have hu := Power.resize_within R a t 13 (Power.size R t 13) (traverse main r hd x P) f
    (Power.question_mono R _) he
  have hl := Power.large R a t 13
  have h₂ := Power.two R a t 13
  have hw := Size.plus h₂ (setup_bound main r hd x) (Nat.pow_le_pow_left hl 61)
  dsimp only [expand,Query.Within,Query.localCost,Query.requests]
  rw [Query.localCost_bind,Query.localCost,Nat.add_zero,Query.requests_bind,Query.requests,
    List.append_nil]
  simp only [finalRates,Power.rates,Rates.limits,PrimitiveCost.power_eval]
  exact ⟨(Nat.add_le_add_left hu.1 _).trans (Size.up h₂ hw (by decide : 62 ≤ 63)),
    hu.2.1.trans (Nat.pow_le_pow_left hl 61),
    fun q hq => (hu.2.2 q hq).trans (Nat.pow_le_pow_left hl 13)⟩

def service : PrimitiveService (finalRates r d) d 10 where
  expand _ _ x := expand main r hd x

theorem service_correct : (service main r hd).Correct :=
  fun _ _ x f hv h => expand_correct main r hd x f hv.1 h

theorem service_priced : (service main r hd).Priced :=
  fun _ _ x f hc => expand_within main r hd x f hc

def tableRates (r : Rates) (d : ℕ) := PrimitiveCost.rates (finalRates r d) 10

def tables : Tables.Reduction (tableRates r d) d :=
  (service main r hd).reduction (by omega)

theorem tables_correct : (tables main r hd).Correct :=
  (service main r hd).reduction_correct _ (service_correct main r hd)

theorem tables_priced : (tables main r hd).Priced :=
  (service main r hd).reduction_priced _ (service_priced main r hd)

end GI.Tables.Fixed.Enumeration
