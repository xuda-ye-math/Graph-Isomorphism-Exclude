module

public import Isomorphism.LogSquared.EntryRAM.Dispatch
public import Isomorphism.LogSquared.RelativeRAM.Tuple.Installed

@[expose] public section

/-! # Closing the simple stage with a uniform vector-pair service -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.RelativeEntry

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks
open GI.RAM.First.Quartic.Inflation GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear GI.Quartic.Large.Linear.Jobs.VectorRAM
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.Vector.Homogeneous.Relative
open GI.LogSquared.Feedback GI.Tables GI.Tables.Fixed
open GI.LogSquared.Wide.Wire.Payload GI.LogSquared.Wide.Wire.RelativeRun
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : ℕ}
variable {main : GI.CFSG} {r : Rates}

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open GI.Bound GI.Faithful.Ordinary.Frame.Mixed GI.RAM.Quartic
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Wide.Wire.ProjectedPlay (PairStage PairData Runs)

namespace Active
variable {z : α → Trial e r} (h : Active Γ z)
include h

variable (main : GI.CFSG) (hn : ∀ i, (z i).x.origin = none)

theorem first :
    Word Γ (fun i => Affine.Nonprincipal.dispatch (z i).act ((z i).first (hn i)).out) :=
  Affine.Nonprincipal.first h.data (fun i => (z i).view)
    (fun i => (z i).simple) (fun i => (z i).x.origin_none (hn i))

theorem hit (b : ∀ i, (z i).x.Reply) (hb : ∀ i, ((z i).first (hn i)).out = .inl (b i)) :
    Plays Γ (fun i => (z i).port.log ((z i).solve main))
      (fun i => (z i).reply ((z i).port.output ((z i).solve main))) := by
  have a := Affine.Data.firstHit (fun i => ((z i).first (hn i)).out) (h.first hn) b hb
  apply (Plays.done a).congr
  · intro i
    rw [(z i).search_log main (hn i),hb i,(z i).hit]
    rfl
  intro i
  rw [(z i).search_out main (hn i),hb i,(z i).hit]
  rfl

theorem seed (w : ∀ i, (z i).x.Seed) (hw : ∀ i, ((z i).first (hn i)).out = .inr (w i)) :
    Plays Γ (fun i => (z i).port.log ((z i).solve main))
      (fun i => (z i).reply ((z i).port.output ((z i).solve main))) := by
  have a := h.data.firstSeed (fun i => ((z i).first (hn i)).out) (h.first hn)
    (fun i => (z i).view) w hw
  have d : Marked.Data Γ (fun i => (z i).source (w i)) := ⟨⟨a⟩,h.supply.shown.degree,h.supply.shown.scale⟩
  let last := fun i => (z i).last main (hn i) (w i)
  have next := (h.packet main w d).bind (r := fun i => (z i).port.log (last i))
    (v := fun i => (z i).reply ((z i).port.output (last i))) (by
      intro β f packet
      let q := fun i => z (f i)
      have s := h.supply.reindex f
      exact s.table (fun i => (q i).p) (M := fun i => (q i).N) (fun i => (q i).b.i)
        (RelativeTuplePlay.cells main r) (fun i => (q i).bounds)
        (fun i => (q i).table main (w (f i))) (fun i => (q i).visible main (hn (f i)) (w (f i)))
        (fun i => (q i).fits main (hn (f i)) (w (f i)))
        (packet.congr (fun i => congrArg
          (fun T => (((q i).table main (w (f i))).packet T).encode) (q i).same)))
  apply next.congr
  · intro i
    rw [(z i).search_log main (hn i),hw i,(z i).seed_log]
  intro i
  rw [(z i).search_out main (hn i),hw i,(z i).seed_out]

theorem search (hn : ∀ i, (z i).x.origin = none) :
    Plays Γ (fun i => (z i).port.log ((z i).solve main))
      (fun i => (z i).reply ((z i).port.output ((z i).solve main))) := by
  let t := fun i => ((z i).first (hn i)).out
  apply Plays.cases (Affine.Data.seedFlag t (h.first hn))
  · let e := @Subtype.val α (fun i => (t i).isRight = true)
    have hex (i : {i // (t i).isRight = true}) : ∃ w, t (e i) = .inr w := by
      have hi : (t (e i)).isRight = true := i.property
      cases eq : t (e i) <;> rw [eq] at hi
      · contradiction
      · exact ⟨_,rfl⟩
    choose w hw using hex
    exact (h.reindex e).seed main (fun i => hn (e i)) w hw
  let e := @Subtype.val α (fun i => ¬(t i).isRight = true)
  have hex (i : {i // ¬(t i).isRight = true}) : ∃ b, t (e i) = .inl b := by
    have hi : ¬(t (e i)).isRight = true := i.property
    cases eq : t (e i) <;> rw [eq] at hi
    · exact ⟨_,rfl⟩
    · exact (hi rfl).elim
  choose b hb using hex
  exact (h.reindex e).hit main (fun i => hn (e i)) b hb

theorem solve :
    Plays Γ (fun i => (z i).port.log ((z i).solve main))
      (fun i => (z i).reply ((z i).port.output ((z i).solve main))) := by
  apply Plays.cases h.data.originFlag
  · let e := @Subtype.val α (fun i => (z i).x.origin.isSome = true)
    choose v hv using fun i => Option.isSome_iff_exists.mp
      (show (z (e i)).x.origin.isSome = true from i.property)
    have k := h.reindex e
    apply (k.stage.compare v (fun i => (z (e i)).x.target + v i)
      (k.data.originRow v hv) (k.data.shiftedRow v hv)).congr
    · exact fun i => ((z (e i)).translation_log main (v i) (hv i)).symm
    exact fun i => congrArg (z (e i)).reply
      ((z (e i)).translation_out main (v i) (hv i)).symm
  let e := @Subtype.val α (fun i => ¬(z i).x.origin.isSome = true)
  exact (h.reindex e).search main (fun i => Option.not_isSome_iff_eq_none.mp i.property)

end Active

end GI.LogSquared.Wide.Wire.RelativeEntry
end
