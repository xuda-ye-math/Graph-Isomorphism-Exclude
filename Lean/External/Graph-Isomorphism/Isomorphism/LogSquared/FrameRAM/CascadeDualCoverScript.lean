module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualCoverRead

@[expose] public section

/-! # Only listed representatives issue requests -/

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
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

open DualAxis FrameTree FrameTree.Levels
namespace Dual
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.Position.Batches.Mixed GI.FiniteAlgebra.Dispatch GI.RAM.Auxiliary.SingleExponential.Double
namespace Response
variable {G : α → Type} [∀ i, Group (G i)] {n : α → ℕ}
    (p : ∀ i, G i →* Perm (n i)) (K : ∀ i, Subgroup (G i)) (l : ∀ i, List (G i))
variable (hp : ∀ i, Function.Injective (p i)) (hn : Num Γ n)
  (rs : PermList Γ (fun i => (l i).map (p i)))
variable {c : α → Control} {w m : α → ℕ} {f : α → Policy}

abbrev front (p : ∀ i, G i →* Perm (n i)) (b : Σ i, G i) :=
  (Codec.permutation (n b.1)).put (p b.1 b.2)

abbrev letters (p : ∀ i, G i →* Perm (n i)) (Γ : Formula.Context α) :=
  (Γ.reindex (@Sigma.fst α G)).adjoin (front p)

include hn rs in
theorem script {r : ∀ i, G i → Option (GeneratorCoset (K i))}
    {s : ∀ i, G i → List Ticket}
    (u : Stage (letters p Γ)
      (fun z => dialogue (f z.1) (s z.1 z.2))
      (fun z => Solvable.reply ((p z.1).comp (K z.1).subtype) (r z.1 z.2)))
    (v : ∀ i g, StrictBill (c i) (w i) (m i) (s i g)) :
    ∃ t : α → List Ticket, Stage Γ (fun i => dialogue (f i) (t i)) (bundle p K l r) ∧
      ∀ i, StrictBill (c i) (w i) ((l i).length * m i) (t i) := by
  let b := fun i => (l i).length
  let key := fun z : Σ i, Fin (b i) => (⟨z.1,(l z.1).get z.2⟩ : Σ i, G i)
  have inc : Inclusion (Γ.reindex (@Sigma.fst α G)) (Γ.bindFin b) key :=
    ⟨some,fun _ _ => rfl⟩
  have count := Atom.Probe.count (l := l) (f := fun i => ⇑(p i)) rs
  have items := Atom.Probe.entries (l := l) (f := fun i => ⇑(p i)) rs hn
  let d := fun i (j : Fin (b i)) => s i ((l i).get j)
  have h : Stage (Γ.bindFin b) (fun z => dialogue (f z.1) (d z.1 z.2))
      (fun z => Solvable.reply ((p z.1).comp (K z.1).subtype) (r z.1 ((l z.1).get z.2))) :=
    Cascade.reduce (y := front p) inc items u
  refine ⟨fun i => (List.finRange (b i)).flatMap (d i),
    weaken (Cascade.vector count h) (fun i => flatten (f i) (d i) _) (fun _ => rfl),?_⟩
  intro i
  have e := StrictBill.collect (List.finRange (b i)) (t := d i) (m := fun _ => m i)
    (fun j => v i ((l i).get j))
  simpa only [List.map_const',List.length_finRange,List.sum_replicate,smul_eq_mul,b] using e

end Response
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
