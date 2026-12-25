module

public import Isomorphism.LogSquared.DigitRAM.Return
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply

@[expose] public section

/-! # A missing coset makes no call and a present one makes exactly one -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Tables.Fixed GI.LogSquared.Cyclic GI.FiniteAlgebra.Transport
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace Station
variable (s : Station)
open GI.RAM.ShortRead
open GI.Faithful.Window
open GI.LogSquared.ProjectionRAM
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear
open GI.RAM.First.Quartic.LabelScheme

open GI.RAM.QuarticProjection.Cyclic (pairs)
abbrev pair := s.t.Source × s.t.Source
abbrev sourcePair := Wreath.square s.t.faithful
variable (K : Cyclic.Block) (z : s.t.Pairs) (ok : answers z.answer ⊆ s.W)
    (a : GeneratorCoset s.pair) (ha : a.solutions ⊆ s.W)

theorem numbered : Pullback.coset s.source (CompareGraph.typed a ha) =
    Pullback.coset s.sourcePair a := by
  unfold Pullback.coset
  apply congrArg (Payload.cosetCodec _).put
  change GeneratorCoset.mk
    ((Service.liftList _ a.generators (CompareGraph.holds _ ha)).map
      (s.sourcePair ∘ s.W.subtype)) (s.sourcePair a.rep) = _
  rw [← List.map_map,Service.liftList_map]
  rfl

theorem response (y : Option (GeneratorCoset s.W)) :
    Pullback.reply s.source y =
      Pullback.reply s.sourcePair (y.map (GeneratorCoset.project s.W.subtype)) := by
  cases y <;> simp only [Pullback.reply,Option.map_none,Option.map_some,
    GeneratorCoset.project,List.map_map]; rfl

def log : Script :=
  match e : z.answer with
  | none => []
  | some c =>
    let t := CompareGraph.typed c (A := s.W) (by rw [e] at ok; exact ok)
    [(s.request t).event K]

abbrev out := Cyclic.step K s.t s.m s.p s.prime z ok

theorem misses (e : z.answer = none) :
    s.log K z ok = [] ∧ pairs s.t (s.out K z ok) = [false] := by
  cases z
  simp only at e
  subst_vars
  exact ⟨rfl,rfl⟩

theorem found (e : z.answer = some a) :
    let w := CompareGraph.typed a ha
    s.log K z ok = [(s.request w).event K] ∧
    pairs s.t (s.out K z ok) = Pullback.reply s.source (s.restore w (s.answer K w)) := by
  cases z
  simp only at e
  subst_vars
  exact ⟨rfl,(response s (s.restore (CompareGraph.typed a ha) (s.answer K _))).symm⟩

end Station

end GI.LogSquared.DigitRAM
end
