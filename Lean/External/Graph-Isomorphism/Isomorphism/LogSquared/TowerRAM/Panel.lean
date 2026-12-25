module

public import Isomorphism.LogSquared.TowerRAM.Timeline

@[expose] public section

/-! # A certificate for the original matrix and its single projected comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.RAM.First.Quartic.Inflation GI.LogSquared.Feedback
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.LogSquared.Affine.Raw (Item)
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open RecoveryPlay
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open GI.Quartic.Large.Linear
open GI.LogSquared.Affine (Marker)
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect (Source Fields)

namespace Panel

variable (p : Sweep.Port) (u : ShortPerfect.Source) (v : u.Grid)
    (ht : p.d = u.s.x.d) (ok : u.valid v)

def top : Numbered p.d u.s.x.F.degree u.top.range where
  action := u.projected.action
  gens := u.projected.gens
  injective := u.projected.injective
  generated := u.projected.generated
  classBound := ht.symm ▸ u.projected.classBound

abbrev split := (Equations.head (top p u ht) (Early.letters p.F)).split

def Compared (s : Script) (y : GI.Tables.Answer u.top.range) : Prop :=
  ∃ (bound : (u.checked v ok).measure (top p u ht) ≤ p.N)
    (margin : Labels.Margin (split p u ht) p.F p.c p.w p.u p.N),
    let D := (p.tables (split p u ht) (u.checked v ok) bound margin).body
    s = p.log D ∧ y = p.output D

def Result (main : GI.CFSG) (e : ℕ) (s : Script) (y : GI.Tables.Answer u.top.range) : Prop :=
  ∃ (l : u.Orbit → u.Orbit → Script) (r : Script) (ok : u.valid v),
    (∀ a b, Returned main e p u a b (l a b) (v a b)) ∧
    Compared p u v ht ok r y ∧ s = (u.w.orbitPairs u.s.gamma).flatMap (fun a => l a.1 a.2) ++ r

abbrev pair (y : GI.Tables.Answer u.top.range) :=
  Driver.frame (u.packed v) ++ Solvable.reply u.projected.action y

end Panel

end GI.LogSquared.Wide.Wire.TowerPlay
end
