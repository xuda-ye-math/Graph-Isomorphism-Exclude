module

public import GIReduce.Table.Fixed.Alignment
public import Isomorphism.First.Caller.Align.Interface

@[expose] public section

/-!
# Moving between an aligned grid and its stabilizer scope

The forward direction turns the entire aligned packet into the numbered
stabilizer table. The reverse direction consumes the original packet
followed by the projected stabilizer answer. Both interfaces expose
only register zero and restore the remaining machine state.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables
open GI.Faithful (Numbered)

variable {G : Type} [Group G] {s d a : ℕ}
    {R : Numbered d s G} {t : Tables.Input G} (x : Tables.Residual R t a)

def adjustInput := alignedRaw R x.p x.a x.c x.u

def adjustOutput := (packet x.scope.base x.action x.restricted).encode

def backInput (z : Answer x.acting) := adjustInput x ++
  (Faithful.Payload.cosetCodec s).option.put (z.map (GeneratorCoset.project x.scope.base.action))

def backOutput (z : Answer x.acting) :=
  (Faithful.Payload.cosetCodec s).option.put ((x.restore z).map (GeneratorCoset.project R.action))

structure Adjust where
  forward : ℕ → Program
  back : ℕ → Program
  A : ℕ → ℕ
  b : ℕ
  forward_run : ∀ k {G : Type} [Group G] {s d a : ℕ} {R : Numbered d s G}
      {t : Tables.Input G} (x : Tables.Residual R t a), x.Valid → ∀ u, First.low u → First.high k u →
    RunsTo (forward k) (u.set 0 (adjustInput x)) (u.set 0 (adjustOutput x))
      (A k * ((adjustInput x).length+2)^b)
  back_run : ∀ k {G : Type} [Group G] {s d a : ℕ} {R : Numbered d s G}
      {t : Tables.Input G} (x : Tables.Residual R t a) (z : Answer x.acting),
      ∀ u, First.low u → First.high k u →
    RunsTo (back k) (u.set 0 (backInput x z)) (u.set 0 (backOutput x z))
      (A k * ((backInput x z).length+2)^b)

end GI.Graph.FirstPlans.Frame.Layers
