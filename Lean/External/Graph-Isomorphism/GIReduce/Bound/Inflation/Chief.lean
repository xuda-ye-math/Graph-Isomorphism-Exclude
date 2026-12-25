module

public import GIReduce.Bound.Inflation.Stage
public import GIReduce.Bound.Inflation.Packet
public import GIReduce.Bound.Inflation.Prepare

@[expose] public section

/-!
# A complete perfect step

There is no diagonal test when the incoming answer is empty.
Otherwise, recover coordinates and issue exactly one faithful
intersection request. The resulting correlated coset is compressed
on the original domain. Its size is independent of the inflated
degree used by the test.
-/

namespace GI.Faithful.Inflated

open GI.Faithful.Layer GI.Tables GI.Simple GI.FiniteAlgebra.Transport

variable {d k N a b : ℕ} {t : TopQuestion d} (h : SmallIndex k N t)
    (he : t.J.cyclicLifts = []) (hd : 5 ≤ d) (bound : ExceptionalOrder.{0} d a)
    (L : Family (exponentNeeded k a)) (hc : ∀ D h, (L D h).Correct) (e : ℕ)
    {B U : Slice t.J} (w : PerfectStep B U) (z : t.AtSlice U)

def chief : t.AtSlice B :=
  match hh : z.data.answer with
  | none => reject w.chief.strict.le z hh
  | some x =>
    let r := w.recover hd bound
    let D := r.1
    let s := solve L hd e (request D x N) (test_bound t D h he x)
    let y := restore (number t D N) (image t D) x t.faithful t.faithful_injective s.1
    ⟨⟨y,z.data.visits+(preparation w a+r.2+s.2)⟩,by
      intro p
      have hs := correct L hd e hc (request D x N) (test_bound t D h he x)
      rw [restore_exact _ _ _ _ _ _ hs]
      have hq := z.exact p
      rw [hh] at hq
      constructor
      · rintro ⟨hx,hf⟩
        obtain ⟨hl,hr,hu⟩ := hq.mp hx
        exact ⟨hl,hr,(image_iff t D hu).mp hf⟩
      · rintro ⟨hl,hr,hb⟩
        have hu : t.quotient U p.1 = t.quotient U p.2 :=
          congrArg (Wreath.map (Fin t.q) (B.passage U w.chief.strict.le)) hb
        exact ⟨hq.mpr ⟨hl,hr,hu⟩,(image_iff t D hu).mpr hb⟩⟩

theorem chief_length {x : GeneratorCoset (t.Source × t.Source)}
    (hx : (chief h he hd bound L hc e w z).data.answer = some x) :
    x.generators.length ≤ t.measure^108 := by
  unfold chief at hx
  split at hx
  · contradiction
  · exact (restore_length _ _ _ _ _ _ hx).trans
      ((Nat.pow_le_pow_left (show t.points+t.points ≤ 4*t.points by omega) _).trans t.step_cap)

def chiefExponent (k a e b : ℕ) :=
  max (max 97 (listingExponent*44) + 1) (exponent (exponentNeeded k a) e b) + 1

theorem chief_price (hp : ∀ D h, (L D h).Priced b) :
    (chief h he hd bound L hc e w z).data.visits ≤ z.data.visits +
      (capacity d k a N)^chiefExponent k a e b := by
  have h₂ : 2 ≤ capacity d k a N := (by decide : 2 ≤ 16).trans (enough h.1)
  have hn : 2 ≤ N := (by decide : 2 ≤ 16).trans (t.min_measure.trans h.1)
  unfold chief
  split
  · exact Nat.le_add_right _ _
  · rename_i x _
    let D := (w.recover hd bound).1
    have hs := priced L hd e hp hn (request D x N) (test_bound t D h he x)
    exact Nat.add_le_add_left (Size.plus h₂ (Size.plus h₂ (preparation_bound w h.1)
      (recognition_le w hd bound h.1)) (hs.trans (Nat.pow_le_pow_left (base_le d k a N) _))) _

end GI.Faithful.Inflated
