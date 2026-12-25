module

public import GIReduce.Bound.Quartic.Inflation.Packet
public import GIReduce.Bound.Inflation.Stage

@[expose] public section

/-!
# A perfect chief step without a recognition or direct oracle

Comparison on the numbered diagonal is exactly the extra equality
required at the lower endpoint. Restoration returns the correlated
coset to the original pair of permutation covers.
-/

namespace GI.Quartic.Inflation

open GI.Faithful GI.Faithful.Layer GI.Tables GI.Simple

variable {d k N b : ℕ} {t : TopQuestion d} {B U : Slice t.J}

variable (e : ℕ) (w : PerfectStep B U) (z : t.AtSlice U)

def chief : t.AtSlice B :=
  match hh : z.data.answer with
  | none => Inflated.reject w.chief.strict.le z hh
  | some x =>
    let s := Window.solve e (request t w x)
    let y := Inflated.restore (number t w) (Inflated.image t (action w)) x
      t.faithful t.faithful_injective s.1
    ⟨⟨y,z.data.visits + (Inflated.preparation w (d^2) + s.2)⟩,by
      intro p
      have hs := Window.solve_correct e (request t w x)
      rw [Inflated.restore_exact _ _ _ _ _ _ hs]
      have hq := z.exact p
      rw [hh] at hq
      constructor
      · rintro ⟨hx,hf⟩
        obtain ⟨hl,hr,hu⟩ := hq.mp hx
        exact ⟨hl,hr,(Inflated.image_iff t (action w) hu).mp hf⟩
      · rintro ⟨hl,hr,hb⟩
        have hu : t.quotient U p.1 = t.quotient U p.2 :=
          congrArg (Wreath.map (Fin t.q) (B.passage U w.chief.strict.le)) hb
        exact ⟨hq.mpr ⟨hl,hr,hu⟩,(Inflated.image_iff t (action w) hu).mpr hb⟩⟩

theorem chief_length {x : GeneratorCoset (t.Source × t.Source)}
    (hx : (chief e w z).data.answer = some x) :
    x.generators.length ≤ t.measure^108 := by
  unfold chief at hx
  split at hx
  · contradiction
  · exact (Inflated.restore_length _ _ _ _ _ _ hx).trans
      ((Nat.pow_le_pow_left (show t.points+t.points ≤ 4*t.points by omega) _).trans t.step_cap)

def chiefExponent (k e : ℕ) := max 97 (directExponent k e) + 1

theorem chief_price (hd : 5 ≤ d) (h : SmallIndex k N t) (he : t.J.cyclicLifts = []) :
    (chief e w z).data.visits ≤ z.data.visits + (capacity d k N)^chiefExponent k e := by
  have h₂ : 2 ≤ capacity d k N :=
    (by decide : 2 ≤ 16).trans (enough k (t.min_measure.trans h.1))
  unfold chief
  split
  · exact Nat.le_add_right _ _
  · rename_i x _
    exact Nat.add_le_add_left (Size.plus h₂ (preparation_bound hd h w)
      (charge_bound hd h he w x e)) _

end GI.Quartic.Inflation
