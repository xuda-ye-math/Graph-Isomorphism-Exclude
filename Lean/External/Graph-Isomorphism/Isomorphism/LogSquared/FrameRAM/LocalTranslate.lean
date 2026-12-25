module

public import Isomorphism.LogSquared.FrameRAM.LocalEmpty
public import GIMachine.First.Restrict.Distinct

@[expose] public section

/-! # Accessing mapped ranks and computing regular translations -/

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
theorem mapped {Y : α → Type} (l : ∀ i, List (Y i)) (f : ∀ i, Y i → ℕ)
    (w : Word Γ (fun i => Codec.nat.list.put ((l i).map (f i)))) :
    Num (Γ.bindFin fun i => (l i).length) (fun z => f z.1 ((l z.1).get z.2)) := by
  let n := fun i => (l i).length
  let k := fun z : Σ i, Fin (n i) => z.2.cast (List.length_map (f z.1) (as := l z.1)).symm
  apply (Restrict.get_num (xs := fun z => (l z.1).map (f z.1))
    (i := k) (w.liftFin n) (Num.finIndex Γ n)).congr
  intro z
  simp only [List.get_eq_getElem,List.getElem_map]
  rfl

theorem Read.regular {a : α → Space} (d : Read Γ a) (g : ∀ i, (a i).G) (hg : Label Γ g) :
    Num (Γ.bindFin fun i => (a i).order)
      (fun z => (a z.1).label (((a z.1).labels.rows.get z.2) * (g z.1)⁻¹)) := by
  let m := fun i => (a i).order
  exact (d.lift m).mul (g := fun z : Σ i, Fin (m i) => (a z.1).labels.rows.get z.2)
    (h := fun z : Σ i, Fin (m i) => (g z.1)⁻¹) (numbered _) ((d.inv (g := g) hg).liftFin m)
end Local

end Node

end GI.LogSquared.FrameRAM
end
