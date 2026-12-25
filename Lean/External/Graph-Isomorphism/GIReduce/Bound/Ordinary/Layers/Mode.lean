module

public import GIReduce.Bound.Ordinary.Layers.VectorPrice

@[expose] public section

/-!
# The two additional steps between runs

Only the perfect comparison asks an external intersection question.
An elementary step uses the original bounded affine service.
-/

namespace GI.Faithful.Ordinary.Layers

open GI.Bound GI.Faithful.Layer GI.Simple GI.Faithful.Inflated

variable {d a b : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {c q : Rules} {B U : Slice (j.single hd).J}

structure Access (c q : Rules) (j : Internal d) (a b : ℕ) where
  support : Perfect.Support c q a j
  order : ExceptionalOrder.{0} d a
  affine : AffineSolver d c.index
  price : affine.Priced b
  packet : packetPrice.eval (Scales.mk d).P j.measure ≤ q.prices.bits.eval (Scales.mk d).P j.measure
  ambient : c.ambient = q.ambient
  index : c.index = q.index

abbrev Dialogue (F : Frame j) (q : Rules) := Query (fun u : F.Request q => u.val.Reply)

def stepPrice (a b e : ℕ) := (vectorPrice b e).plus (Perfect.price a e)

namespace Mode

variable (m : Mode F hd c B U) (s : Access c q j a b) (e : ℕ) (z : (j.single hd).Pairs)

def run : Dialogue F q (j.single hd).Pairs :=
  match m with
  | .vector hb v h =>
    letI := v
    let t := j.single hd
    let r := vectorRaw t v.strict.le (leaves t B U hb h s.affine s.price) z
    .charge (vectorFee t e r.visits) (.done r)
  | .chief _ h => Perfect.play s.order e z s.support h

variable (f : ∀ u : F.Request q, u.val.Reply)

theorem valid (hz : (j.single hd).Valid U z)
    (hf : ∀ u ∈ (m.run s e z).requests f, u.val.Good (f u)) :
    (j.single hd).Valid B ((m.run s e z).run f) := by
  cases m with
  | vector hb v h => exact vector_valid _ v.strict.le _ z hz
  | chief w h => exact Perfect.valid s.support s.order e h z f hz hf

theorem short : (j.single hd).ShortList ((m.run s e z).run f) := by
  cases m with
  | vector hb v h => exact vector_short _ v.strict.le _ z
  | chief w h => exact Perfect.short s.support s.order e h z f

theorem calls : ((m.run s e z).requests f).length ≤ 1 := by
  cases m with
  | vector => exact Nat.zero_le _
  | chief w h => exact Perfect.calls s.support s.order e h z f

theorem priced (hz : (j.single hd).ShortList z) :
    (m.run s e z).localCost f ≤ (stepPrice a b e).eval (Scales.mk d).F j.measure := by
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  cases m with
  | vector hb v h =>
    simp only [run,Query.localCost,Nat.add_zero]
    exact (vector_price e hd (vector_visits _ _ _ _)).trans (Nat.le_add_right _ _)
  | chief w h =>
    exact (Perfect.priced s.order e s.support h z f hz).trans (Nat.le_add_left _ _)

end Mode

end GI.Faithful.Ordinary.Layers
