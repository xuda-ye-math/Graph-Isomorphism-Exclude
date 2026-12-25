module

public import Isomorphism.LogSquared.LocalRAM.Controller
public import GIReduce.Bound.LogSquared.Layers.Tree
public import Isomorphism.First.Quartic.Ordinary.Layers.Read

@[expose] public section

/-!
# Early control on the uncompressed two-stage dialogue

Each remaining request has its own script. Flattening these scripts
commutes with substitution into the early controller, in order.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Feedback.Pass

open GI.Quartic.OrdinaryRAM
open GI.RAM GI.RAM.Formula GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {α β : Type} {Γ : Formula.Context α} {x : α → StageInput} {b : Bool}

open GI.Faithful

namespace Early

variable (u : StageInput) (fee : ℕ) (f : u.F.RawServices u.ht u.hd)
    (s : u.F.RawRemaining u.ht u.hd → Script)

abbrev tree := u.F.rawLayers u.ht u.hd fee
abbrev dispatch := u.F.rawResolve u.ht u.hd fee

def route : Route u false where
  fee := fee
  service := u.F.rawSimulated u.ht u.hd fee f
  trace q := ((dispatch u fee q).requests f).flatMap s

abbrev visited := (route u fee f s).path (route u fee f s).all

theorem trace_eq :
    ((tree u fee).requests f).flatMap s =
      (route u fee f s).calls (route u fee f s).all := by
  erw [tree,Frame.rawLayers_requests,Frame.rawEarlyTrace,Frame.early_requests,List.flatMap_assoc]
  rfl

theorem result_eq :
    u.j.encodeReply ((tree u fee).run f) =
      u.j.encodeReply (readFirst u.j
        ((route u fee f s).all.run (route u fee f s).service)) := by
  erw [tree,Frame.rawLayers_run,Frame.early,Query.run_bind]
  rfl

theorem below {q : (u.stage false).Job} (hq : q ∈ visited u fee f s)
    (r : u.F.RawRemaining u.ht u.hd) (hr : r ∈ (dispatch u fee q).requests f) :
    r ∈ (tree u fee).requests f := by
  erw [tree,Frame.rawLayers_requests,Frame.rawEarlyTrace,Frame.early_requests]
  exact List.mem_flatMap.mpr ⟨q,hq,hr⟩

variable {P : StageInput → Prop} (op : Operations P) (hx : Given Γ x)
    (ok : ∀ i, P (x i)) (cost : α → ℕ)
    (g : ∀ i, (x i).F.RawServices (x i).ht (x i).hd)
    (logs : ∀ i, (x i).F.RawRemaining (x i).ht (x i).hd → Script)

include op hx ok in
theorem replay
    (direct : Plays Γ (fun i => (route (x i) (cost i) (g i) (logs i)).trace .upper)
      (fun i => (x i).j.encodeReply ((route (x i) (cost i) (g i) (logs i)).service .upper)))
    (handlers : Handlers Γ (fun i => route (x i) (cost i) (g i) (logs i))
      (fun i => (route (x i) (cost i) (g i) (logs i)).all)) :
    Plays Γ (fun i => ((tree (x i) (cost i)).requests (g i)).flatMap (logs i))
      (fun i => (x i).j.encodeReply ((tree (x i) (cost i)).run (g i))) := by
  let r := fun i => route (x i) (cost i) (g i) (logs i)
  have h := Pass.stage (p := r) op hx ok direct handlers
  refine Plays.congr (Plays.finish h
    (v := fun i => (x i).j.encodeReply (readFirst (x i).j ((r i).all.run (r i).service))) ?_)
    (fun i => (trace_eq (x i) (cost i) (g i) (logs i)).symm)
    (fun i => (result_eq (x i) (cost i) (g i) (logs i)).symm)
  intro β k hw
  exact GI.Quartic.OrdinaryRAM.Regular.Layers.first (hx.reindex k)
    (fun i => (r (k i)).all.run (r (k i)).service) hw

end Early

end GI.LogSquared.Feedback.Pass
end
