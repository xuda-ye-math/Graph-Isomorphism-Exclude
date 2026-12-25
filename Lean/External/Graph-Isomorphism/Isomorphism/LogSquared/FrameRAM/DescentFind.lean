module

public import Isomorphism.LogSquared.FrameRAM.DescentEntry

@[expose] public section

/-! # Invert a position number after deleting the used coordinates -/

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

theorem locate (h : Entry Γ (fun i => (b i).node) l)
    (m : Mask Γ (fun i => (b i).node) l (fun i => (b i).B))
    (j : ∀ i, Fin (positions (b := b i) (l i)).length)
    (k : ∀ i, Fin (l i).length) (z : Num Γ (fun i => (k i).val))
    (eq : ∀ i, ((positions (b := b i) (l i)).get (j i)).val = (l i).get (k i)) :
    Num Γ (fun i => (j i).val) := by
  have s := Survive.listed (B := fun i => (b i).B) h.toWeights m
  let n := fun i => (positions (b := b i) (l i)).length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have test := bit_eq_num (Survive.old_at s inc Sigma.snd (Num.finIndex Γ n)) (z.liftFin n)
  apply firstFin (p := fun i t => (Survive.old (l i) (b i).B t).val = (k i).val)
    (Survive.size s) test j
  · intro i
    exact congrArg Fin.val ((h.distinct i).get_inj_iff.mp
      ((Survive.index _ _ _).symm.trans (eq i)))
  intro i t lt he
  have a := (Survive.index (l i) (b i).B t).trans (congrArg (l i).get (Fin.ext he))
  exact lt.ne (congrArg Fin.val ((Survive.distinct _ (b i).B (h.distinct i)).get_inj_iff.mp
    (Subtype.ext (a.trans (eq i).symm))))

end Descent

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
