module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualCover

@[expose] public section

/-! # Shifting answers in a serialized batch before merging -/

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

abbrev bundle (r : ∀ i, G i → Option (GeneratorCoset (K i))) (i : α) :=
  series (fun j : Fin (l i).length => Solvable.reply ((p i).comp (K i).subtype)
    (r i ((l i).get j)))

theorem get {b : α → ℕ} {x : ∀ i, Fin (b i) → Bits}
    (v : Word Γ (fun i => series (x i))) :
    Word (Γ.bindFin b) (fun z => x z.1 z.2) := by
  have inc : Inclusion Γ (Γ.bindFin b) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact series_get (Γ := Γ.bindFin b) (n := fun z => b z.1) (f := fun z => x z.1)
    (v.weaken inc) (fun z => z.2) (Num.finIndex Γ b)

include hp hn rs in
theorem readMerge (r : ∀ i, G i → Option (GeneratorCoset (K i)))
    (u : Word Γ (bundle p K l r)) :
    Word Γ (fun i => Solvable.reply (p i) (merge (K i) (l i) (r i))) := by
  let m := fun i => (l i).length
  let g := fun z : Σ i, Fin (m i) => (l z.1).get z.2
  have count := Atom.Probe.count (l := l) (f := fun i => ⇑(p i)) rs
  have items := Atom.Probe.entries (l := l) (f := fun i => ⇑(p i)) rs hn
  refine rowMerge (Γ := Γ) (G := G) (X := G) p (fun i => PrefixRead.raw (p i) (hp i))
    l (fun i => piece (K i) (r i)) hn count ?_
  refine sharedShift (Γ := Γ.bindFin m) (G := fun z => G z.1)
    (H := fun z => ↥(K z.1)) (n := fun z => n z.1)
    (fun z => p z.1) (fun z => (K z.1).subtype) g (fun z => r z.1 (g z))
    (hn.liftFin m) items ?_
  exact get (b := m) (x := fun i j => Solvable.reply ((p i).comp (K i).subtype)
    (r i ((l i).get j))) u

end Response
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
