module

public import Isomorphism.LogSquared.LocalRAM.Fragment

@[expose] public section

/-!
# A continuation follows the responses actually obtained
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

universe z
variable {Z : Type} {I : Type z} {Ans : I → Type}
    {valid : ∀ i, Ans i → Prop} {n k : ℕ}
    {D : Fragment (P.recall x) Y good True mass 0 work calls}
    (tail : Y → Query Ans Z)
    (L : ∀ i, Fragment (P.recall x) (Ans i) (valid i) True mass 0 a b)

theorem Reports.chain {gain : ℕ} {done : Z → Prop}
    (he : ∀ y, good y → ∀ g, (∀ i ∈ (tail y).requests g, valid i (g i)) →
      done ((tail y).run g))
    (ht : ∀ y g, (tail y).localCost g ≤ n ∧ ((tail y).requests g).length ≤ k)
    (hb : k+1 ≤ gain^4)
    (h : Reports W P f D l) {s : I → Script}
    (ok : ∀ i ∈ D.chainLog tail L f, Reports W P f (L i) (s i)) :
    Reports W P f (D.chain tail L he ht hb) (l ++ (D.chainLog tail L f).flatMap s) := by
  change Record W P f x (D.chainVisits tail L f) ((D.continueWith tail L).requests f) _
  rw [Fragment.chainVisits,Fragment.continueWith_requests]
  exact Record.append h (Record.flatten _ ok)

theorem Reports.zero {g : Internal d} (H : Frame g) (S : Zero.Space F c u' H)
    (hd : 5 ≤ d) (cost : ℕ)
    (port : 0 < H.taskMass → B.Port x g.Reply g.Good H.taskMass) :
    Reports W P f (Zero.choose H (P.recall x) S hd cost port)
      (if hz : H.taskMass = 0 then outside W f (Zero.packet H hd hz S w)
       else let q := (port (Nat.pos_of_ne_zero hz)).child
            [(true :: W.input (B.next x q),W.result P f (B.next x q))]) := by
  unfold Zero.choose
  split
  · exact Record.probe _
  exact direct_reports _

end GI.LogSquared.Feedback.Local
end
