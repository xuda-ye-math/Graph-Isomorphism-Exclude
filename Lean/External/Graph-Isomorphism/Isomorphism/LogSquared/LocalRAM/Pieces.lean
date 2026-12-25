module

public import Isomorphism.LogSquared.LocalRAM.Chain

@[expose] public section

/-!
# Flattening all reached structural legs of an ordinary execution

The returned value is taken from the actual execution. Only legs
requested by the raw layers need a local script.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.Local

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Driver (frame)

open GI.Tasks
universe u v

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.LogSquared.Wide
variable {d w u' e a b m : ℕ} {j : Internal d} {F : Frame j} {c : Rules}
    {B : Branch.{u,v,0}} {x : B.Node}
    {W : Wire B (Wide.reply (F := F) (c := c) (w := w) (u := u'))}
    {P : B.Program (Wide.reply (F := F) (c := c) (w := w) (u := u'))}
    {f : Inputs F c w u'} {l : Script}
    {Y : Type} {good : Y → Prop} {guard : Prop} {mass eqns work calls : ℕ}

variable {g : Internal d} {H : Frame g} {ht : H.Exact} {hd : 5 ≤ d}
    (fee : ℕ) (D : ∀ q : H.RawRemaining ht hd, Pieces.Leg (P.recall x) work calls q)
    {s : H.RawRemaining ht hd → Script}

theorem pieces (ok : ∀ q ∈ Pieces.asked fee D f, Reports W P f (D q) (s q)) :
    Capture W P f x (Pieces.run fee D) (Pieces.children fee D f)
      ((Pieces.asked fee D f).flatMap s) :=
  Capture.substitute (H.rawLayers ht hd fee) (fun q => (D q).body)
    (v := fun q => (D q).visits f) (s := s) ok

theorem structural (ok : ∀ q ∈ Pieces.asked fee D f, Reports W P f (D q) (s q))
    (he : g.Reply = B.Reply x)
    (expand : P.expand x (P.recall x) =
      (Pieces.run fee D).bind (fun y => .done (cast he y)))
    (visits : P.trace x f = Pieces.children fee D f) :
    Record W P f x (P.trace x f) ((P.execute x).requests f)
      ((Pieces.asked fee D f).flatMap s) ∧
    W.result P f x = W.output x (cast he ((H.rawLayers ht hd fee).run (Pieces.supplied D f))) := by
  rw [Wire.result,P.unfold_execute,expand,visits,Query.requests_bind,Query.requests,List.append_nil]
  refine ⟨pieces fee D ok,?_⟩
  rw [Query.run_bind,Pieces.run,Query.run_substitute]
  rfl

end GI.LogSquared.Feedback.Local
end
