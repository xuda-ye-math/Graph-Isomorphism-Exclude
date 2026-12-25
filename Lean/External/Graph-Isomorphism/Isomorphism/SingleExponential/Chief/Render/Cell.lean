module

public import Isomorphism.SingleExponential.Chief.Point
public import Isomorphism.SingleExponential.Chief.Plan
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Cell

@[expose] public section

/-!
# An installed label and its mixed subgroup in the original numbering
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V]

abbrev Row := Fin (z.C.jointRows z.main).length

variable (r : z.Row)

abbrev atom := z.C.atRow z.main r
abbrev rowAct := z.u.comp (z.atom r).group.subtype
abbrev subAct := (z.rowAct r).comp (z.atom r).shortDisplay.K.subtype

abbrev branch (aux : GI.RAM.Auxiliary.SingleExponential.Solver) (g : (z.atom r).group) :=
  (z.atom r).shortDisplay.shortBranch aux z.C.scalarBasis z.hd (z.atom r).shortDisplay_respects
    ((z.atom r).action.π z.y.source) ((z.atom r).action.π z.y.target) g

theorem distinctLocal : DistinctWide (z.atom r).shortDisplay := by
  intro j
  let : DecidableEq (z.atom r).shortDisplay.G := (z.atom r).shortDisplay.dec
  exact List.nodup_dedup _

def evalCell (g : (z.atom r).group) : Cell :=
  ofWide (z.atom r).shortDisplay z.C.scalarBasis (z.distinctLocal r) z.y g

abbrev rate := adaptive d z.M.dimension

theorem admissible (g : (z.atom r).group) : Admissible (z.evalCell r g) z.rate :=
  ⟨z.hd.trans (adaptive_ge d _),(z.atom r).shortDisplay.degree z.hd,le_rfl,
    adaptive_gamma ((z.atom r).shortDisplay.relativeBound (z.atom r).shortDisplay_respects).gamma⟩

theorem eval_eq (aux : GI.RAM.Auxiliary.SingleExponential.Solver) (g : (z.atom r).group) :
    (Mixed.SingleExponential.test aux (z.admissible r g)).answer = (z.branch r aux g).answer := rfl

end Point

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

def Shown.layers (w : Shown Γ z) :
    ChiefScan.Layers Γ (M := fun i => (z i).M)
      (fun i => (z i).u) (fun i => (z i).job) (fun i => (z i).C) :=
  ⟨w.data,fun i => (z i).view,w.survey⟩

def BranchVisible (aux : GI.RAM.Auxiliary.SingleExponential.Solver) : Prop :=
  ∀ {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V], Shown Γ z →
    ∀ (r : ∀ i, (z i).Row), Num Γ (fun i => (r i).val) →
    ∀ (g : ∀ i, ((z i).atom (r i)).group),
      Scan.Table Γ (fun i => (z i).rowAct (r i) (g i)) →
      Word Γ (fun i => Pullback.reply ((z i).subAct (r i))
        ((z i).branch (r i) aux (g i)).answer)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
