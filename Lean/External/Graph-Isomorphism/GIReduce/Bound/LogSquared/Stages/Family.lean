module

public import GIReduce.Bound.LogSquared.Stages.Cover
public import GIReduce.Bound.LogSquared.Active.Transcript
public import GIReduce.Bound.LogSquared.Principal.Install

@[expose] public section

/-!
# The two ordinary exits share an extensible family of auxiliary jobs
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Stages
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}}
open GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage

abbrev jobs (R : Frame j) (e : ℕ) (hd : 5 ≤ d) (X : Tariff.Auxiliary.{i}) :=
  (Active.packets R e hd).sum ((Principal.packets R e hd).sum X)

def marked : (Active.packets R e hd).Inclusion (jobs R e hd X) :=
  (Active.packets R e hd).inl _

def linear : (Principal.packets R e hd).Inclusion (jobs R e hd X) :=
  ((Principal.packets R e hd).inl X).trans ((Active.packets R e hd).inr _)

def remaining : X.Inclusion (jobs R e hd X) :=
  ((Principal.packets R e hd).inr X).trans ((Active.packets R e hd).inr _)

abbrev At (R : Frame j) (e : ℕ) (hd : 5 ≤ d) (X : Tariff.Auxiliary.{i}) (c : Rules)
    (w u : ℕ) (v : (jobs R e hd X).Job) :=
  Respond R e (jobs R e hd X) c w u (.inr v)

end GI.LogSquared.Wide.Stages
end
