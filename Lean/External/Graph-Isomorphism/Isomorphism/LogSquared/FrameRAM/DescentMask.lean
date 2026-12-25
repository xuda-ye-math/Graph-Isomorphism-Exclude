module

public import Isomorphism.LogSquared.FrameRAM.DescentPositions

@[expose] public section

/-! # A child mask can be tested at any original position -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
open GI.LogSquared.Positions GI.Service
namespace Sheet
variable {b : Sheet} {x : b.Mark}

namespace Descent
variable (c : Descent x) {p : b.node.Model}

variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {x : ∀ i, (b i).Mark}
    {p : ∀ i, (b i).node.Model} (c : ∀ i, Descent (x i))
    {R : ∀ i, Model.Room (p i)} {D : ∀ i, (b i).node.Book (l i)}
    {w : ∀ i, (b i).Hit} {t : ∀ i, (b i).group} {ys : ∀ i, List (b i).node.Y}

open GI.RAM.First.Quartic.LabelScheme

theorem mask (h : Entry Γ (fun i => (b i).node) l)
    (m : Mask Γ (fun i => (b i).node) l (fun i => (b i).B))
    (C : ∀ i, Finset ((c i).child (p i)).v.P.I)
    (u : Mask Γ (fun i => (c i).child (p i)) (fun i => positions (b := b i) (l i)) C) :
    Mask Γ (fun i => (b i).node) l (fun i => expand (b := b i) (C i)) := by
  have s := Survive.listed (B := fun i => (b i).B) h.toWeights m
  intro β Δ e inc j hj
  let k := fun i => (positions (b := b (e i)) (l (e i))).length
  have ie : Inclusion Γ (Δ.bindFin k) (e ∘ Sigma.fst) :=
    ⟨some ∘ inc.port,fun r z => inc.value r z.1⟩
  have hk := Num.finIndex Δ k
  have hmem := u ie Sigma.snd hk
  have hold := Survive.old_at s ie Sigma.snd hk
  have test := bit_and hmem (bit_eq_num hold (hj.liftFin k))
  apply (bit_exists (q := fun i t =>
    (positions (b := b (e i)) (l (e i))).get t ∈ C (e i) ∧
    (Survive.old (l (e i)) (b (e i)).B t).val = (j i).val)
    ((Survive.size s).weaken inc) test).congr
  intro i
  exact congrArg bit (propext ((c (e i)).hits (p (e i)) (l (e i))
    (h.full (e i)) (h.distinct (e i)) (C (e i)) (j i)).symm)

end Descent

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
