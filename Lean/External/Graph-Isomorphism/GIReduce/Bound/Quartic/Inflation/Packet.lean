module

public import GIReduce.Bound.Quartic.Inflation.Scale
public import GIReduce.Bound.Inflation.Prepare

@[expose] public section

/-!
# Encoding the listed diagonal test and restoring its lift

The request and the answer use the actual small domain. The lift
back to the paired subgroup includes the full restricted kernel.
The cost guard allows compression only after that lift.
-/

namespace GI.Quartic.Inflation

open GI.Faithful GI.Faithful.Layer GI.Tables GI.Simple

variable {d k N b : ℕ} {t : TopQuestion d} {B U : Slice t.J}
    (hd : 5 ≤ d) (h : SmallIndex k N t) (he : t.J.cyclicLifts = [])
    (w : PerfectStep B U) (z : GeneratorCoset (t.Source × t.Source))

include hd h in
theorem preparation_bound :
    Inflated.preparation w (d^2) ≤ (capacity d k N)^97 := by
  let C := capacity d k N
  have hN := t.min_measure.trans h.1
  have h₁ : 16 ≤ C := enough k hN
  have h₂ : 2 ≤ C := by omega
  have hw : t.J.degree ≤ C := by
    have := t.degree_le
    have : t.measure ≤ C := h.1.trans (size_le d k N)
    omega
  have hp : requestScale d ≤ C := (request_le_work d).trans (parameter_le k hN)
  have hu := Nat.pow_le_pow_left hw 2
  have hv := Size.plus h₂ (Size.mul hu hu) (Size.mul (Size.one (by omega : 3 ≤ C)) hu)
  have hl := (min_le_left w.context.seed.order
    ((Scales.mk d).P ^ sparseExponent (d^2) 0)).trans ((seed_order w _).trans hp)
  have hx : d+1 ≤ C := (Nat.le_succ _).trans ((degree_le_request hd).trans hp)
  have hext : Inflated.extent w w.context.seed (d^2) ≤ C^8 :=
    Size.plus h₂ (Size.plus h₂ hv (Size.one (by omega : 1 ≤ C)))
      (Size.plus h₂ (Size.one hl) (Nat.pow_le_pow_left hx 6))
  have ha := (Layer.atom_units t h.1).trans (Nat.pow_le_pow_left (ordinary_le hd k N) _)
  have hb := Nat.pow_le_pow_left hext 12
  rw [← pow_mul] at hb
  exact Size.plus h₂ ha hb

include hd h he

theorem request_bits : (request t w z).measure ≤ (capacity d k N)^5 :=
  (Inflated.test_size (number t w) (Inflated.image t (action w)) z).trans
    (Nat.pow_le_pow_left (request_bound hd h he w z) _)

theorem reply_bits (r : (request t w z).Reply) (hr : (request t w z).Good r) :
    ((request t w z).encodeReply r).length ≤ (capacity d k N)^5 :=
  ((request t w z).reply_size r hr).trans (Nat.pow_le_pow_left (request_bound hd h he w z) _)

theorem restricted_length (hz : z.generators.length ≤ t.measure^108) :
    (Inflated.restricted (number t w) (Inflated.image t (action w)) z
      t.faithful t.faithful_injective).kernel.length ≤ (capacity d k N)^6 := by
  have h₂ : 2 ≤ capacity d k N :=
    (by decide : 2 ≤ 16).trans (enough k (t.min_measure.trans h.1))
  have hm : t.points + t.points ≤ capacity d k N :=
    (Size.up ((by decide : 2 ≤ 16).trans t.min_measure)
      (Size.add ((by decide : 2 ≤ 16).trans t.min_measure) t.points_bound t.points_bound)
      (by decide : 2+1 ≤ 26)).trans ((Layer.base t h.1).trans (ordinary_le hd k N))
  have hn := (Nat.le_add_right _ 2).trans (request_bound hd h he w z)
  have hl := (Layer.grow t h.1 hz (by decide : 108 ≤ 26*5)).trans
    (Nat.pow_le_pow_left (ordinary_le hd k N) _)
  apply (Inflated.kernel_length _ _ _ _ _).trans
  exact Size.plus h₂ hl (Size.mul (Size.add h₂ (Size.one hn) (Size.one hm))
    (Size.add h₂ (Size.one hm) (Size.one hn)))

theorem lift_length (hz : z.generators.length ≤ t.measure^108)
    (r : (request t w z).Reply) (hr : (request t w z).Good r)
    {y : GeneratorCoset (t.Source × t.Source)}
    (hy : Inflated.lift (number t w) (Inflated.image t (action w)) z
      t.faithful t.faithful_injective r = some y) :
    y.generators.length ≤ (capacity d k N)^7 := by
  cases r with
  | none => contradiction
  | some r =>
    cases Option.some.inj hy
    change (List.map _ (List.map _ r.generators) ++ _).length ≤ _
    erw [List.length_append,List.length_map,List.length_map]
    have h₂ : 2 ≤ capacity d k N :=
      (by decide : 2 ≤ 16).trans (enough k (t.min_measure.trans h.1))
    have hn := (Nat.le_add_right _ 2).trans (request_bound hd h he w z)
    exact Size.plus h₂ ((hr.2 r rfl).trans (Nat.pow_le_pow_left hn _))
      (restricted_length hd h he w z hz)

end GI.Quartic.Inflation
