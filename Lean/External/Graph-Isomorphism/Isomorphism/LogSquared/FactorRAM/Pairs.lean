module

public import Isomorphism.LogSquared.FactorRAM.Tests

@[expose] public section

/-! # Reading the order test for the graph of a small chart -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.FactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.Cascade (allowance capacity)

open GI.Abelian.Realize

open GI.Quartic.Large.Linear.Engine.Order (binary_order)
open GI.RAM.First.Quartic.Inflation.Affine.Principal (equal_num)

namespace Small

open GI.Tables.Label.Decode
open GI.RAM.First.Atom.General.Paired (view)

variable {m : ℕ}

def target (m : ℕ) : Atom.View where
  G := Alt m
  X := Fin m
  D := SmallAlt.natural m
  n := m
  e := Equiv.refl _
  order := List.map_id _

theorem order_pair (v : Atom.View) (p : List (v.G × Alt m)) :
    (view v (target m)).D.order p = PairTest.order v.D (SmallAlt.natural m) p := by
  exact ((view v (target m)).D.order_eq p).trans (PairTest.order_eq _ _ p).symm

variable (v : α → Atom.View) (hn : Num Γ (fun i => (v i).n))

include hn

theorem pair (x : ∀ i, (v i).G) (a : Alt m)
    (hx : Scan.Table Γ (fun i => (v i).act (x i))) :
    Scan.Table Γ (fun i => (view (v i) (target m)).act (x i,a)) :=
  Atom.Pointwise.join_table hn (Num.const Γ m) hx
    (q := fun _ => (target m).act a) (Word.const Γ _)
    (fun i => Atom.General.Paired.left (v i) (target m) (x i,a)) (fun i => Atom.General.Paired.right (v i) (target m) (x i,a))

theorem trial (c : SmallAlt.Plan m) (x y : ∀ i, (v i).G)
    (hx : Scan.Table Γ (fun i => (v i).act (x i)))
    (hy : Scan.Table Γ (fun i => (v i).act (y i))) :
    Num Γ (fun i => bit (c.trial (v i).D (x i) (y i) = true)) := by
  have a := order_eq v hn (fun i => [x i,y i])
    (((PermList.empty _).cons hy).cons hx) (m.factorial / 2)
  have b := order_eq (fun i => view (v i) (target m)) (hn.add (Num.const _ m))
    (fun i => [(x i,c.a),(y i,c.b)])
    (((PermList.empty _).cons (pair v hn y c.b hy)).cons (pair v hn x c.a hx)) (m.factorial / 2)
  apply (bit_and (torsion v hn y hy 3) (bit_and a b)).congr
  intro i
  simp only [SmallAlt.Plan.trial,PairTest.test,Bool.and_eq_true,decide_eq_true_eq]
  erw [← order_pair (v i) [(x i,c.a),(y i,c.b)]]
  rfl

end Small

end GI.LogSquared.Wide.Wire.FactorPlay
end
