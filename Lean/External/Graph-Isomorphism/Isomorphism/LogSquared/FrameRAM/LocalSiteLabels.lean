module

public import Isomorphism.LogSquared.FrameRAM.LocalGroupMotion
public import Isomorphism.LogSquared.FrameRAM.LocalGenerators
public import Isomorphism.LogSquared.FrameRAM.Barrier

@[expose] public section

/-! # Projecting the current generators to the inherited table -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service
variable {r W u : α → ℕ} {v : α → Node} {l : ∀ i, List (v i).v.P.I}
  {m : ∀ i, (v i).Model} {t : ∀ i, Inventory (v i).profile (r i) (W i) (u i)}
variable {j : ∀ i, Fin (l i).length}

namespace Loaded
variable (h : Loaded Γ l m t) (hj : Num Γ (fun i => (j i).val))
include h hj

theorem current : Seen Γ (fun i => (t i).front ((l i).get (j i))) :=
  h.front (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ j hj

theorem atLabel (y : ∀ i, (v i).H) (hy : Scan.Table Γ (fun i => (v i).act (y i))) :
    Label Γ (a := fun i => ((t i).front ((l i).get (j i))).space)
      (fun i => (v i).labels ((l i).get (j i)) (y i)) :=
  h.label (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ j hj
    (fun i => (v i).v.q.incl (y i))
    (Word.congr hy fun i => congrArg (Codec.permutation _).put ((m i).agrees (y i)).symm)

theorem generatorsAt (d : Data Γ v) :
    PermList Γ (fun i => ((v i).seeds.map ((v i).labels ((l i).get (j i)))).map
      ((t i).front ((l i).get (j i))).space.display.act) := by
  let n := fun i => (v i).seeds.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hj' := Atom.Probe.entries (l := fun i => (v i).seeds) (f := fun i => (v i).act)
    d.seeds d.degree
  have hn := Atom.Probe.count (l := fun i => (v i).seeds) (f := fun i => (v i).act) d.seeds
  let y := fun z : Σ i, Fin (n i) => (v z.1).seeds.get z.2
  have hy := (h.pull inc).atLabel (j := fun z => j z.1) (hj.liftFin n) y hj'
  let b := fun i => ((t i).front ((l i).get (j i))).space
  let f := fun i => ⇑(b i).display.act ∘ ⇑((v i).labels ((l i).get (j i)))
  have hp := ((h.current hj).toRead.lift n).regularTable hy
  apply Word.congr (Atom.Probe.mapTables (l := fun i => (v i).seeds) f hn hp)
  exact fun i => congrArg (Codec.permutation _).list.put List.map_map.symm
end Loaded
end Local

end Node

end GI.LogSquared.FrameRAM
end
