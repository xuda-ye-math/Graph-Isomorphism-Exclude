module

public import Isomorphism.SingleExponential.Chief.Render.Small
public import Isomorphism.SingleExponential.Chief.Render.Large
public import Isomorphism.SingleExponential.Chief.Render.RoutesData
public import Isomorphism.SingleExponential.Chief.Render.Term
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Motions

@[expose] public section

/-!
# Recovering all independent words for the displayed ambient generators
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
attribute [local irreducible] Frame.Chief.letterCount

open Mixed.EvaluationRAM.Header Mixed LabelScheme

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

namespace Parsed

set_option maxHeartbeats 1000000

private theorem generatorsAt {β : Type} {Δ : Context β} {e : β → α}
    {m : α → ℕ} {xs : ∀ i, List (Perm (m i))}
    (s : PermList Γ xs) (inc : Inclusion Γ Δ e) :
    PermList Δ (fun i => xs (e i)) := Word.weaken s inc

variable (h : Parsed Γ z r)
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
    (g : ∀ i, ((z i).atom (r i)).group)
    (w : ∀ i, ((z i).atom (r i)).table.AmbientAt)
    (hw : Motion Γ (fun i => (z i).evalCell (r i) (g i)) w)

include h hw in
private theorem readSources : SmallSources Γ z r w := by
  intro β Δ e inc a ha
  let t := fun i => (z (e i)).atom (r (e i))
  have l := h.weaken inc
  have im := hw.outer inc (fun i => Sum.inl (a i)) (l.siteSmall a ha)
  have src : Sites Δ (fun i => z (e i)) (fun i => r (e i))
      (fun i => Sum.inl ((t i).source (w (e i)) (a i))) :=
    Spectral.At.congr im fun i => (t i).outer_source (w (e i)) (a i)
  exact l.slotOf src

private theorem localEntry (a : ∀ i, ((z i).atom (r i)).Small)
    (u : ∀ i, ((z i).atom (r i)).DataGroup)
    (hu : Entry Γ (fun i => (z i).evalCell (r i) (g i)) (fun i => Sum.inl (a i)) u) :
    LocalAt Γ z r (fun i => Sum.inl (a i)) u :=
  hu

include h s in
private theorem recoverAt (a : ∀ i, ((z i).atom (r i)).Small)
    (ha : Active Γ z (fun i => (a i).val))
    (u : ∀ i, ((z i).atom (r i)).DataGroup)
    (hu : LocalAt Γ z r (fun i => Sum.inl (a i)) u) :
    Scan.Table Γ (fun i => (z i).u (((z i).atom (r i)).shortPreimage
      (((z i).atom (r i)).representative (a i))
      (((z i).atom (r i)).component (a i) (u i))).val) :=
  h.preimage (fun i => ((z i).atom (r i)).representative (a i)) (h.transports s a ha).1
    (fun i => ((z i).atom (r i)).component (a i) (u i)) (LocalAt.fromEntry a u hu)

include h hw s in
private theorem readSmallAt (a : ∀ i, ((z i).atom (r i)).Small)
    (ha : Active Γ z (fun i => (a i).val))
    (hb : Active Γ z (fun i => (((z i).atom (r i)).source (w i) (a i)).val)) :
    Scan.Table Γ (fun i => (z i).u ((((z i).atom (r i)).shortRouting (w i)).small (a i)).val) := by
  let b := fun i => ((z i).atom (r i)).source (w i) (a i)
  let u : ∀ i, ((z i).atom (r i)).DataGroup := fun i => (w i).val.base (.inl (b i))
  have raw := localEntry (z := z) (r := r) g b u
    (hw.base (here Γ) (fun i => Sum.inl (b i)) (h.siteSmall b hb))
  exact h.recoverAt s a ha u (LocalAt.transfer raw
    (fun i => congrArg Sum.inl (((z i).atom (r i)).table.sources_kind (w i) (a i))))

include hw in
private theorem motionAt {β : Type} {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Motion Δ (fun i => (z (e i)).evalCell (r (e i)) (g (e i))) (fun i => w (e i)) :=
  hw.weaken inc

include h hw s in
private theorem readSmall (src : SmallSources Γ z r w) :
    SmallWords Γ z r w (fun i => ((z i).atom (r i)).shortRouting (w i)) := by
  intro β Δ e inc a ha
  have sg := generatorsAt s inc
  have q := h.weaken inc
  exact q.readSmallAt sg
    (fun i => g (e i)) (fun i => w (e i)) (motionAt (z := z) (r := r) g w hw inc) a ha (src inc a ha)

include h s hw in
theorem routing :
    ∃ f : ∀ i, ((z i).atom (r i)).Routing (w i), VisibleRouting Γ z r w f := by
  have src : SmallSources Γ z r w := h.readSources g w hw
  refine ⟨fun i => ((z i).atom (r i)).shortRouting (w i), h.readSmall s g w hw src, ?_, src⟩
  intro β Δ e inc j hj
  exact (h.weaken inc).bigWord (fun i => g (e i)) (fun i => w (e i))
    (motionAt (z := z) (r := r) g w hw inc) j hj

end Parsed

set_option maxHeartbeats 900000 in
theorem Parsed.allRoutes (h : Parsed Γ z r)
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
    (g : ∀ i, ((z i).atom (r i)).group)
    (a : Indexed Γ (fun i => (z i).evalCell (r i) (g i))) :
    ∃ f : ∀ x : Σ i, (z i).Index (r i) (g i), ((z x.1).atom (r x.1)).Routing
      ((z x.1).termAt (r x.1) (g x.1) x.2),
      VisibleRouting (Γ.bindFin fun i => ((z i).evalCell (r i) (g i)).D.ambient.length)
        (fun x => z x.1) (fun x => r x.1)
        (fun x => (z x.1).termAt (r x.1) (g x.1) x.2) f := by
  let m := fun i => ((z i).evalCell (r i) (g i)).D.ambient.length
  have sg := s.liftFin m
  exact (h.liftFin m).routing sg (fun x => g x.1)
    (fun x => (z x.1).termAt (r x.1) (g x.1) x.2) a.motions

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
