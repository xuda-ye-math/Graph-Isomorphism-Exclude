module

public import Isomorphism.LogSquared.VectorRAM.Solve
public import Isomorphism.LogSquared.PanelRAM.Ready
public import Isomorphism.LogSquared.GuardRAM.Entries

@[expose] public section

/-! # Reading the two principal vector addresses and the recursive address -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Motion
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Bound GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.LogSquared.Feedback
open GI.Quartic.Large.Linear
open GI.LogSquared.Wide.Focused Track VectorEntry.Carrier
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
variable {e : ℕ}
set_option maxRecDepth 3200
set_option maxHeartbeats 850000


open VectorEntry
open Jobs.VectorRAM
open GI.LogSquared.CoreRAM (Packet)

open Cost GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype
variable {h : Host e} {a b m : ℕ} {E : Test e}
abbrev Paid (h : Host e) (a b m : ℕ) :=
  Service h.x.F e h.extra h.c h.w h.u
    (workFee h.x.j (coefficient e a b)) (limit h.x.j (Cost.requests e m))

structure Ready (hf : h.fee ≤ workFee h.x.j b) (S : Panel.Services h a b m)
    (V : Paid h a b m) : Prop where
  compare : ∀ v t x y p g, S.compare v t x y p g =
    comparison v h.fee (enlarge h.fee hf) V t x y p g
  probe : ∀ v t p g, S.probe v t p g = VectorEntry.probe v h.fee (enlarge h.fee hf) V t p g
  child : ∀ (v : VectorEntry.Child h.x.F e) g, S.rest (.inl v) g =
    V v.frame v.problem v.bounded v.sourced v.roots v.reached v.localMass _ g rfl rfl
      v.pair id (fun _ p => p)

variable {hf : h.fee ≤ workFee h.x.j b} {S : Panel.Services h a b m}
    {V : Paid h a b m} (r : Ready hf S V) (ok : Runs (h := h) V E)
    (v : Wide.Principal.Packet h.x.F e h.x.hd)
    (t : v.item.task.Label v.frame)
include r ok

theorem Ready.compared (ord : v.item.task.Ordered) (x y : GI.FiniteAlgebra.Solvable.part t)
    (p : Track.Reaches h.x.F e (show Principal.Question v.item v.live from (.compare t x y)).state) :
    let z : h.extra.Job := .inr (.inl (Stages.replace v (.compare t x y) p))
    h.Writes (rule E h) z (S.compare v t x y p (h.P.recall (.inr z))) := by
  intro z
  erw [r.compare]
  dsimp only [VectorEntry.comparison]
  apply solved ok
  · exact (GI.LogSquared.CoreRAM.Site.comparison v ord t x y p).distinct
  · rfl
  · intro a; rfl

theorem Ready.probed (ord : v.item.task.Ordered)
    (p : Track.Reaches h.x.F e (show Principal.Question v.item v.live from (.probe t)).state) :
    let z : h.extra.Job := .inr (.inl (Stages.replace v (.probe t) p))
    h.Writes (rule E h) z (S.probe v t p (h.P.recall (.inr z))) := by
  intro z
  erw [r.probe]
  dsimp only [VectorEntry.probe]
  apply solved ok
  · exact (GI.LogSquared.CoreRAM.Site.kernel v ord t p).distinct
  · rfl
  · intro a; rfl

theorem Ready.recursive (u : VectorEntry.Child h.x.F e) (ord : u.frame.points.Nodup) :
    let z : h.extra.Job := .inr (.inr (.inl u))
    h.Writes (rule E h) z (S.rest (.inl u) (h.P.recall (.inr z))) := by
  intro z
  erw [r.child]
  exact ok z ⟨u,rfl,rfl,id,fun _ t => t,rfl,fun _ => rfl,ord⟩


theorem Ready.handle (main : GI.CFSG)
    (z : h.extra.Job) (hz : eligible h.x.F e h.x.hd z) (hk : (atJob z).kind = .vector) :
    h.Writes (rule E h) z (Panel.localJob main h hf S z) := by
  rcases z with v | v | v
  · contradiction
  · rcases v with ⟨g,F,he,ord,ext,it,hi,live,q,p⟩
    cases q with
    | compare t x y =>
      let v : Wide.Principal.Packet h.x.F e h.x.hd := ⟨g,F,he,ord,ext,it,hi,live,.compare t x y,p⟩
      exact r.compared ok v t hz.1 x y p
    | probe t =>
      let v : Wide.Principal.Packet h.x.F e h.x.hd := ⟨g,F,he,ord,ext,it,hi,live,.probe t,p⟩
      exact r.probed ok v t hz.1 p
    | preliminary => contradiction
  · cases v with
    | inl u => exact r.recursive ok u hz
    | inr => contradiction

end GI.LogSquared.Wide.Wire.Payload.Motion
end
