module

public import Isomorphism.LogSquared.DigitRAM.Send

@[expose] public section

/-! # Lift and shorten a filtered paired coset in its original source -/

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

abbrev answer (K : Cyclic.Block) (a : GeneratorCoset s.W) :=
  K.solve s.d (s.task a) (s.request a).square (s.request a).short

abbrev restore (a : GeneratorCoset s.W) (r : (s.task a).Reply) :=
  let _ := (Cyclic.faithful s.t s.m).decidableEq
  Filter.restore a s.act (colour s.t s.m s.p s.E) s.source (Cyclic.faithful s.t s.m) r

namespace Read
variable {q : α → Station} (h : Read Γ q)
    (a : ∀ i, GeneratorCoset (q i).W)
    (ha : Word Γ (fun i => Pullback.coset (q i).source (a i)))
include h


include ha

theorem receive (b : ∀ i, ((q i).task (a i)).Reply)
    (hw : Word Γ (fun i => ((q i).task (a i)).respond (b i))) :
    Word Γ (fun i => Pullback.reply (q i).source ((q i).restore (a i) (b i))) := by
  let u := fun i => (q i).source
  let g := fun i => MonoidHom.id (Perm (q i).dim)
  let w := fun i => Cyclic.faithful (q i).t (q i).m
  have hd := h.blocks.add (h.blocks.mul h.degree)
  obtain ⟨l,r⟩ := h.mapped a ha
  have im : Word Γ (fun i => Pullback.coset ((g i).comp (q i).act) (a i)) :=
    Word.append l r
  have b' := Jobs.ChartRAM.Replies.pullAnswer u g w (fun _ => Function.injective_id)
    (hd.add hd) h.dim (fun i => (q i).act) a b ha im
    (hw.congr fun i => WindowCall.plain_reply (b i))
  let _ : ∀ i, DecidableEq (q i).W := fun i => (w i).decidableEq
  exact GI.RAM.QuarticProjection.Cyclic.shorten u w (fun i => Relative.member (u i))
    (fun i => Relative.correct (u i) (w i)) _ (hd.add hd) b'

theorem exchange (K : Cyclic.Block) :
    Plays Γ (fun i => [((q i).request (a i)).event K])
      (fun i => Pullback.reply (q i).source ((q i).restore (a i) ((q i).answer K (a i)))) := by
  apply Plays.finish (Plays.ask (h.send a ha) (fun i => (((q i).request (a i)).event K).2))
  intro β e hw
  exact (h.pull (Δ := Γ.reindex e) e ⟨id, fun _ _ => rfl⟩).receive
    (fun i => a (e i)) (ha.reindex e)
    (fun i => (q (e i)).answer K (a (e i))) hw

end Read

end Station

end GI.LogSquared.DigitRAM
end
