module

public import Isomorphism.LogSquared.RelativeRAM.Power.Trials

@[expose] public section

/-! # Recover fiber indices in the precise order used by the union -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic
variable {A B : Type}

theorem indexed_values (l : List A) (f : A → B) :
    (List.finRange l.length).map (fun i => f (l.get i)) = l.map f := by
  refine List.ext_getElem ?_ ?_
  · simp
  · intro i h1 h2
    simp

namespace Level
variable (u : Level) (a : u.row)
abbrev groupRows := First.Align.sourceRows u.p a
abbrev len := (u.p.children a).points.length
abbrev index := (u.p.children a).atRow
abbrev piece (b : u.row) := Star.pieces u.p u.c a b
abbrev cell (b : u.row) (i : Fin (u.len b)) := u.c (Star.tag u.p a) (u.index b i)
abbrev forget := Star.forget u.x.D.base u.p u.c

theorem pieces (b : u.row) : (List.finRange (u.len b)).map (u.cell a b) = u.piece a b :=
  indexed_values (u.p.children b).points (u.c (Star.tag u.p a))

end Level

variable {u : α → Level}
namespace Fields
variable (h : Fields Γ u)
include h

variable (a : ∀ i, (u i).row) (ha : Num Γ (fun i => (a i).val))
include ha

theorem roster : Word Γ (fun i => Codec.nat.list.put ((u i).groupRows (a i))) := by
  apply (First.Align.Bundle.roster_word (z := fun i => (u i).pair (a i) (a i))
    (h.bundle_word a a ha ha)).congr
  exact fun i => congrArg Codec.nat.list.put
    (Graph.FirstPlans.Frame.Layers.Align.roster_eq (u i).x.D.base (u i).p (a i) (a i) (u i).c)

theorem len : Num Γ (fun i => (u i).len (a i)) := by
  apply (h.roster a ha).headField.congr
  intro i
  change Formula.field (Codec.nat.put ((u i).groupRows (a i)).length ++ _) 0 = _
  rw [field_zero,First.Align.source_length]

theorem index (j : ∀ i, Fin ((u i).len (a i))) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((u i).index (a i) (j i)).val) :=
  (Restrict.atIndex_num (h.roster a ha) hj).congr
    (fun i => First.Align.source_at (u i).p (a i) (j i))

theorem tag : Num Γ (fun i => (Star.tag (u i).p (a i)).val) :=
  h.index a ha (fun i => ⟨0,(u i).p.positive (a i)⟩) (Num.const Γ 0)

end Fields

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
