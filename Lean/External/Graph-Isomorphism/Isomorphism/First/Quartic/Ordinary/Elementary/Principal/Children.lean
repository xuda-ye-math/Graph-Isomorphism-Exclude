module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Delivery

@[expose] public section

/-!
# Replaying the kernel probe and normalized child with the original clips
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


open Layers

namespace Source

variable (s : Source) (w : s.Grid) (t : s.TopAnswer)

theorem fits_request (hs : s.Short w) (ht : GI.Tables.Compact s.x.F.degree t)
    (v : s.ChartCoset) (hv : s.allowed w t = some v) : s.Fits (s.normalized v) := by
  let b : s.Probe := none
  let f : GI.Vector.Affine.Frame.Types.Replies s.N s.gamma s.quotient s.chart := fun x => by
    cases x <;> exact none
  have hm : s.normalized v ∈ (s.submitted w t b).requests
      (preliminaryService s.N s.gamma s.quotient s.chart f) := by
    rw [s.submit_some w t b v hv]
    exact List.mem_cons_self
  exact submit_bounds s.N s.gamma s.task.leaf.simple s.task.leaf.positive
    s.quotient s.chart s.presentation f w hs t b ht (s.normalized v) hm

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h


variable (a : ∀ i, Delivery (u i))

theorem playProbe :
    Plays Γ (fun i => (a i).path (u i).probeMark)
      (fun i => Jobs.response (u i).overKernel (a i).sample) := by
  choose b log answer using fun i => (a i).probe
  have q : Word Γ (fun i => vectorAsk ((u i).probe (u i).base)) :=
    (Word.bit Γ true).append ((Word.bit Γ true).append ((Word.bit Γ false).append h.anchorProbe))
  have raw := Plays.ask q (fun i => Jobs.response (u i).overKernel (b i))
  have clip : Plays Γ (fun i => [(vectorAsk ((u i).probe (u i).base),
      Jobs.response (u i).overKernel (b i))]) (fun i => Jobs.response (u i).overKernel
      (Linked.Input.clip (u i).capacity (b i))) := by
    apply raw.finish
    intro β e hb
    exact Response.clip (fun i => (u (e i)).overKernel) (fun i => b (e i))
      (h.leaf.degree.reindex e) hb (h.leaf.degree.reindex e)
  exact clip.congr (fun i => (log i).symm)
    (fun i => congrArg (Jobs.response (u i).overKernel) (answer i).symm)

theorem playChart (b : ∀ i, (u i).Probe) (v : ∀ i, (u i).Request)
    (hv : ∀ i, (u i).Fits (v i))
    (hq : Word Γ (fun i => (u i).chartWord (b i) (v i))) :
    Plays Γ (fun i => (a i).path ((u i).requestMark (b i) (v i)))
      (fun i => Jobs.response (u i).Cover.subtype ((a i).chart (b i) (v i))) := by
  choose c log answer using fun i => (a i).preliminary (b i) (v i) (hv i)
  have q : Word Γ (fun i => chartAsk ((u i).chartWord (b i) (v i))) :=
    (Word.bit Γ true).append ((Word.bit Γ true).append
      ((Word.bit Γ true).append ((Word.bit Γ false).append hq)))
  have raw := Plays.ask q (fun i => Jobs.response (u i).Cover.subtype (c i))
  have clip : Plays Γ (fun i => [(chartAsk ((u i).chartWord (b i) (v i)),
      Jobs.response (u i).Cover.subtype (c i))]) (fun i => Jobs.response (u i).Cover.subtype
      (Linked.Input.clip (u i).width (c i))) := by
    apply raw.finish
    intro β e hc
    exact Response.clip (fun i => (u (e i)).Cover.subtype) (fun i => c (e i))
      (h.width.reindex e) hc (h.width.reindex e)
  exact clip.congr (fun i => (log i).symm)
    (fun i => congrArg (Jobs.response (u i).Cover.subtype) (answer i).symm)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
