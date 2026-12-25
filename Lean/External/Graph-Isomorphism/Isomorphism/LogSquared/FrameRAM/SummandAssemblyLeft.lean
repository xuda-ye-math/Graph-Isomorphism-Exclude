module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblySeeds
public import Isomorphism.LogSquared.FrameRAM.SharedShift
public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs

@[expose] public section

/-! # Read the entire old component of a comparison coset in the joined numbering -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.FiniteAlgebra.Dispatch
section
variable {n m : α → ℕ}
variable {G : α → Type} [∀ i, Group (G i)]
    (p : ∀ i, G i →* Perm (n i)) (q : ∀ i, G i →* Perm (n i + m i))
    (left : ∀ i g j, q i g (Fin.castAdd (m i) j) = Fin.castAdd (m i) (p i g j))

include left in
theorem restrictReply (z : ∀ i, Option (GeneratorCoset (G i)))
    (hn : Num Γ n) (hm : Num Γ m) (h : Word Γ (fun i => Pullback.reply (q i) (z i))) :
    Word Γ (fun i => Pullback.reply (p i) (z i)) := by
  let c := fun i => (z i).getD ⟨[],1⟩
  obtain ⟨gens,rep⟩ := Pullback.parts q c (hn.add hm) (Pullback.content q z (hn.add hm) h)
  have r := Atom.Pointwise.left_list (fun i => (c i).generators)
    (fun i => ⇑(p i)) (fun i => ⇑(q i)) hn hm gens left
  have t := Atom.Pointwise.left_table (p := fun i => p i (c i).rep)
    (m := m) hn rep (fun i => left i (c i).rep)
  apply (h.iteTop ((Word.bit Γ true).append (Word.append r t)) (Word.bit Γ false)).congr
  intro i
  dsimp only [c]
  cases z i <;> rfl

end

attribute [local instance] jointDefect_normal
variable (a : Assembly)

abbrev back := Passive.back a.s.reduce a.product
abbrev forth := forward a.s.reduce a.product
abbrev earlier := a.s.act.comp a.back
abbrev later := a.regular.comp a.forth

theorem left (g : a.B) (j : Fin a.N) :
    a.act g (Fin.castAdd a.order.degree j) = Fin.castAdd a.order.degree (a.earlier g j) :=
  First.Lift.left (a.earlier g,a.later g) j

theorem right (g : a.B) (j : Fin a.order.degree) :
    a.act g (Fin.natAdd a.N j) = Fin.natAdd a.N (a.later g j) :=
  First.Lift.right (a.earlier g,a.later g) j

namespace Read
variable {a : α → Assembly} (h : Read Γ a)
include h

theorem project (z : ∀ i, Option (GeneratorCoset (a i).B))
    (v : Word Γ (fun i => Solvable.reply (a i).act (z i))) :
    Word Γ (fun i => Solvable.reply (a i).s.act (Result.shift (a i).back 1 (z i))) := by
  let p := fun i => (a i).s.act
  have w := restrictReply (G := fun i => ↥(a i).B) (n := fun i => (a i).N)
    (m := fun i => (a i).order.degree) (fun i => (a i).earlier)
    (fun i => (a i).act) (fun i => (a i).left) z h.degree h.order.degree v
  exact sharedShift p (fun i => (a i).back) (fun _ => 1) z h.degree (neutralImage p h.degree) w

end Read
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
