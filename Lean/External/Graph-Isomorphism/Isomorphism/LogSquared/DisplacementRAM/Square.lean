module

public import Isomorphism.LogSquared.DisplacementRAM.Packet
public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Gather

@[expose] public section

/-! # Replaying all tests in the exact product order -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open GI.LogSquared.Affine (Marker select)
open GI.RAM.First.Affine.Chart.Seed (stages)
open GI.Vector.Affine.Job (Seed)

namespace Data


variable {u : α → Source} (h : Data Γ u) (main : GI.CFSG)
include h


open GI.LogSquared.Wide
variable {q : α → ℕ} (T : ∀ i, Numbered (q i) (u i).m (u i).N.G)
    (ht : ∀ i, (T i).action = (u i).act)
    (hs : ∀ i, (T i).gens = (u i).N.gens)

include ht hs

variable (L : ∀ i, ((u i).orbit main).Index → ((u i).orbit main).Index → (u i).N.Raw)

open GI.Quartic.OrdinaryRAM.Regular.Layers
variable (s : ∀ i, ((u i).orbit main).Index → ((u i).orbit main).Index → Script)
    (cells : Batch.Pairs Γ s (fun i j k => Solvable.reply (u i).act (L i j k)))
include cells

theorem square (ok : ∀ i, Equations.accepted ((u i).rows main) (T i) (L i) = true) :
    Plays Γ (fun i => (Equations.pairs ((u i).orbit main).points.length).flatMap
      (fun z => s i z.1 z.2)) (fun i =>
        ((Equations.table ((u i).rows main) (T i) (L i) (ok i)).packet (T i)).encode) := by
  let M := fun i => Equations.matrix ((u i).rows main) (T i) (L i)
  have aligned : Batch.Pairs Γ s (fun i a b => Solvable.reply (T i).action (M i a b)) := by
    intro β Δ e r he a b ha hb
    apply (cells e r he a b ha hb).finish
    intro γ f hw
    have t := h.pull (Δ := Δ.reindex f) (e ∘ f) r (fun j z => he j (f z))
    exact t.cell main (fun z => a (f z)) (ha.reindex f) (fun z => b (f z)) (hb.reindex f)
      (fun z => T (e (f z))) (fun z => ht (e (f z))) (fun z => L (e (f z))) hw
  apply (Plays.square (h.count main) aligned).finish
  intro β e hw
  have t := h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)
  exact t.packet main (fun z => T (e z)) (fun z => ht (e z)) (fun z => hs (e z))
    (fun z => L (e z)) (fun z => ok (e z))
    (hw.congr fun z => Batch.packed_grid (T (e z)) (M (e z)))

end Data

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
