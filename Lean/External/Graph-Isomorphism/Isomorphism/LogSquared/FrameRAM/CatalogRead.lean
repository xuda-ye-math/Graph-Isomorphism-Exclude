module

public import Isomorphism.LogSquared.FrameRAM.Catalog

@[expose] public section

/-! # Compute the intersection list from subgroup generators -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Subgroup

namespace LocalSylow
variable {G : α → Type} [∀ i, Group (G i)] {n : α → ℕ}
    (u : ∀ i, G i →* Perm (n i)) (faithful : ∀ i, Function.Injective (u i))
    (hn : Num Γ n)

open scoped _root_.Classical
variable (C : ∀ i, Catalog (G i)) (s : ∀ i, List (G i))
    (hc : PermList Γ (fun i => (C i).xs.map (u i)))
    (hs : PermList Γ (fun i => (s i).map (u i)))

include hn faithful in
theorem filterBy (xs : ∀ i, List (G i)) (hx : PermList Γ (fun i => (xs i).map (u i)))
    (h : PermList Γ (fun i => (s i).map (u i))) :
    PermList Γ (fun i => ((xs i).filter fun x => decide (x ∈ listGroup (s i))).map (u i)) := by
  let k := fun i => (xs i).length
  have m := Atom.Probe.count (l := xs) (f := fun i => ⇑(u i)) hx
  have v := Atom.Probe.entries (l := xs) (f := fun i => ⇑(u i)) hx hn
  have b := (h.liftFin k).member v (hn.liftFin k)
  have r := Atom.Probe.singleIf
    (p := fun z => decide ((xs z.1).get z.2 ∈ listGroup (s z.1)) = true) v
    (b.congr (fun z => by simp only [listGroup_map,mem_map_iff_mem (faithful _),decide_eq_true_eq]))
  apply Word.congr (Atom.Probe.collect (l := xs)
    (fun i x => if decide (x ∈ listGroup (s i)) then [u i x] else []) m r)
  intro i
  simp only [Atom.Probe.filter_eq]

include hn faithful hc hs in
theorem intersection :
    PermList Γ (fun i => ((C i).rows (listGroup (s i))).map
      ((u i).comp ((C i).embed (listGroup (s i))))) := by
  apply Word.congr (filterBy u faithful hn s (fun i => (C i).xs) hc hs)
  intro i
  exact congrArg (Codec.permutation _).list.put
    ((congrArg (List.map ⇑(u i)) ((C i).mapped (listGroup (s i))).symm).trans List.map_map)

end LocalSylow

end GI.LogSquared.FrameRAM
end
