module

public import GIReduce.Bound.Enumeration.Inflation.Packet
public import GIReduce.Bound.Inflation.Stage

@[expose] public section

/-!
# A perfect chief step without a recognition or direct oracle

Comparison on the recovered diagonal is exactly the extra equality
required at the lower endpoint. Restoration returns the correlated
coset to the original pair of permutation covers.
-/

noncomputable section

namespace GI.Enumeration.Inflation

open GI.Faithful GI.Faithful.Layer GI.Tables GI.Simple

variable {d k : ℕ} {t : TopQuestion d} {B U : Slice t.J}

variable (main : GI.CFSG.Factors) (hd : 5 ≤ d) (N e : ℕ) (w : PerfectStep B U) (z : t.AtSlice U)

def chief : t.AtSlice B :=
  match hh : z.data.answer with
  | none => Inflated.reject w.chief.strict.le z hh
  | some x =>
    let found := w.recover hd (show ExceptionalOrder.{0} d orderPower from main.aut.order)
    let s := Window.solve e (request main hd w N x)
    let y := Inflated.restore (Inflated.number t (action main hd w) N)
      (Inflated.image t (action main hd w)) x t.faithful t.faithful_injective s.1
    ⟨⟨y,z.data.visits + (Inflated.preparation w orderPower + found.2 + s.2)⟩,by
      intro p
      have hs := Window.solve_correct e (request main hd w N x)
      rw [Inflated.restore_exact _ _ _ _ _ _ hs]
      have hq := z.exact p
      rw [hh] at hq
      constructor
      · rintro ⟨hx,hf⟩
        obtain ⟨hl,hr,hu⟩ := hq.mp hx
        exact ⟨hl,hr,(Inflated.image_iff t (action main hd w) hu).mp hf⟩
      · rintro ⟨hl,hr,hb⟩
        have hu : t.quotient U p.1 = t.quotient U p.2 :=
          congrArg (Wreath.map (Fin t.q) (B.passage U w.chief.strict.le)) hb
        exact ⟨hq.mpr ⟨hl,hr,hu⟩,(Inflated.image_iff t (action main hd w) hu).mpr hb⟩⟩

theorem chief_length {x : GeneratorCoset (t.Source × t.Source)}
    (hx : (chief main hd N e w z).data.answer = some x) :
    x.generators.length ≤ t.measure^108 := by
  unfold chief at hx
  split at hx
  · contradiction
  · exact (Inflated.restore_length _ _ _ _ _ _ hx).trans
      ((Nat.pow_le_pow_left (show t.points+t.points ≤ 4*t.points by omega) _).trans t.step_cap)

def setupExponent (k : ℕ) := packetExponent k * (max 97 (Inflated.listingExponent*44) + 1)

def chiefExponent (k e : ℕ) := max (setupExponent k) (directExponent k e) + 1

theorem chief_price {N : ℕ} (h : SmallIndex k N t) (he : t.J.cyclicLifts = []) :
    (chief main hd N e w z).data.visits ≤ z.data.visits + (capacity d k N)^chiefExponent k e := by
  have h₂ : 2 ≤ capacity d k N :=
    (by decide : 2 ≤ 16).trans (enough k (t.min_measure.trans h.1))
  unfold chief
  split
  · exact Nat.le_add_right _ _
  · rename_i x _
    refine Nat.add_le_add_left (Size.plus h₂ ?_ (charge_bound main hd w h he x e)) _
    rw [setupExponent, pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left (packet_bound hd h) _)
    exact Size.plus ((by decide : 2 ≤ 16).trans (Inflated.enough h.1))
      (Inflated.preparation_bound w h.1) (Inflated.recognition_le w hd _ h.1)

end GI.Enumeration.Inflation
