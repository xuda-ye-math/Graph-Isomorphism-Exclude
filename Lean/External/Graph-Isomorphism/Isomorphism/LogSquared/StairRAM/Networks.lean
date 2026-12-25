module

public import Isomorphism.LogSquared.StairRAM.Select
public import Isomorphism.LogSquared.WideRAM.Driver
public import GIReduce.Bound.LogSquared.Wide.Controller

@[expose] public section

/-!
# Installing both exit tests ahead of the mixed network

The same network controls the charged calls of both passes. In
particular the source bound still uses a maximum, not a product
over the depth of the mixed tree.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

open GI.Faithful.Layer Track
universe i

variable {main : GI.CFSG} {p u l a b m : ℕ}
    (S : ∀ d hd, Networks.{i} main (d := d) hd c w u l a b m)
    (hc : c.prices.bits = Origin.bits w p) (hp : packetExponent ≤ (p+2)*42)
    (r : ℕ)

def family : Family c w where
  use d h := (S d h).compile hc hp r
  correct d h := (S d h).valid hc hp r
  a := 0+((w+2)*r+(r+Cost.coefficient l a b))
  b := r+((p+2)*r+(Stair.price r+(HeightScale.visitExponent+Cost.coefficient l a b)+1))+1
  m := Tree.calls (6*Cost.requests l m)
  u := max (Origin.Action.exponent w p) (max Stair.exponent u)
  price d h := (S d h).price hc hp r

def resumeAt (x : Job) := Tree.resume (S x.d x.hd).build

variable (P : Projections c w) (e : ℕ)
    (D : Direct (cutoff (params c w e).domains))

theorem installed_networks (proj : Projector P (k+1+1+1))
    (port : FaithfulPort (responses (family S hc hp r) P e D) (k+1+1+1))
    (tree : Job.HardReplay (resumeAt S) P (responses (family S hc hp r) P e D) e) :
    Explicit.Uniform :=
  installed _ P e D main proj port
    (Job.visible_of_hard hc hp _ r _ (fun _ => rfl) (responses_good _ P e D) tree)

end GI.LogSquared.Wide.Wire
end
