module

public import Isomorphism.SingleExponential.Auxiliary.History.Forced
public import Isomorphism.SingleExponential.Auxiliary.Basis.Fixed

@[expose] public section

/-!
# Linear data of a forced restriction

Display the current algebra in the ordered common basis, solve its
unit transport problem and compute the stabilizer rows.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM

namespace Equation

abbrev basis (k : Equation) (x : k.Current) := Window.basis k.f.common x.2.rows

end Equation

structure Chart {α : Type} (Γ : Formula.Context α) (k : α → Equation)
    (x : ∀ i, (k i).Current) : Prop where
  algebra : Nonunit.Visible Γ (fun i => (k i).f.common)
  rows : Word Γ (fun i => matrix (k i).f.common (x i).2.rows.list)

namespace Chart

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {k : α → Equation} {x : ∀ i, (k i).Current} (d : Chart Γ k x)
include d

theorem weaken {e : β → α} (z : Inclusion Γ Δ e) :
    Chart Δ (fun j => k (e j)) (fun j => x (e j)) :=
  ⟨d.algebra.weaken z,d.rows.weaken z⟩

theorem map : Map Γ (fun i => ((k i).basis (x i)).2)
    (fun i => (k i).f.common) (fun i => (x i).1.val.toLinearMap) :=
  Motion.embedding d.algebra (fun i => (x i).2.rows) d.rows

theorem current : Nonunit.Visible Γ (fun i => ((k i).basis (x i)).2) :=
  Motion.algebra d.algebra (fun i => (x i).2.rows) d.rows

variable (s : ∀ i, (k i).Forced (x i))
    (hl : Word Γ (fun i => matrix (k i).f.common (s i).l))
    (hm : Word Γ (fun i => matrix (k i).f.common (s i).m))
include hl

theorem fixed : Word Γ (fun i => matrix (k i).f.common (s i).rows.list) :=
  Motion.subalgebra d.algebra _ hl (fun i => (x i).2.rows) d.rows

include hm

theorem choose :
    Word Γ (fun i => unitCode ((k i).basis (x i)).2 (s i).choose) :=
  Motion.choose d.algebra (fun i => (x i).2.rows) d.rows _ _ hl hm

end Chart

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
