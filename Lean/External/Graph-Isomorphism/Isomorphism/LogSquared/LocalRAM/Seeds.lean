module

public import Isomorphism.LogSquared.LocalRAM.RowControl

@[expose] public section

/-!
# Row obligations before the first projection

A seed describes only the initial comparison. The rest of the script
is the fixed bilateral plan. The seed predicate is a specification
and is never supplied to the replay machine as advice.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

structure Seeds where
  short : ∀ x : Row, Option x.shortState → Script → Prop
  long : ∀ x : Row, Option x.longState → Script → Prop

abbrev Row.joined (x : Row) (main : GI.CFSG) :=
  x.hi.joined x.w main.factors main.outer_estimates

abbrev AffineSpec := ∀ (u : StageInput) (q : GI.LogSquared.Affine.Raw.Item u.F u.hd),
  q.Reply → Script → Prop

namespace Seeds

variable (main : GI.CFSG)

def accepts (d : ℕ) (S : Seeds) (u : StageInput) :
    ∀ (b : Bool) (w : u.Pair), Option (u.Twin b w) → Script → Prop
  | false,w,a,s => let x : Row := ⟨u,w⟩
                   u.d = d ∧ x.short.Accepts (S.short x) a s
  | true,w,a,s => let x : Row := ⟨u,w⟩
                  u.d = d ∧ (x.long (x.joined main)).Accepts (S.long x) a s

def policy (d : ℕ) (S : Seeds) (aff : AffineSpec) : Pass.Policy where
  row := S.accepts main d
  upper := Exit.accepts d
  affine := aff

end Seeds

variable {α : Type} {Γ : Formula.Context α}

structure Visible (Γ : Context α) (x : α → Row) : Prop where
  screen : Pass.Screen Γ (fun i => (x i).u)
  pair : Word Γ (fun i => (x i).u.pair (x i).w)

structure ExpandedData (main : GI.CFSG) (Γ : Context α) (x : α → Row) : Prop where
  base : Row.LongBasis Γ x
  left : PermList Γ (fun i => ((x i).joined main).first.relations.map (x i).longLeft.presented.permutation)
  right : PermList Γ (fun i => ((x i).joined main).second.relations.map (x i).longRight.presented.permutation)

end Bilateral
end GI.LogSquared.Wide.Wire
end
