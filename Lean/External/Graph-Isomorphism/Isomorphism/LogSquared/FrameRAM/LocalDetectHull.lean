module

public import Isomorphism.LogSquared.FrameRAM.LocalSiteImage
public import GIReduce.LogSquared.Positions.TreeDualDetectAxes

@[expose] public section

/-! # Normal closures from regular permutations of all conjugates -/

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
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
open GI.LogSquared.Wide.Wire GI.Service
variable {g h : ∀ i, (a i).G} {S : ∀ i, Subgroup (a i).G} {f : ∀ i, (a i).DualList}
open DualAxis.Detect

def Space.conjugates (b : Space) (x : b.G) := b.labels.rows.map (fun y => y * x * y⁻¹)

theorem Space.generatedHull (b : Space) (x : b.G) : listGroup (b.conjugates x) = hull x := by
  apply congrArg Subgroup.closure
  ext y
  simp only [conjugates,Set.mem_ofPred_eq,List.mem_map,b.labels.all,true_and,
    Group.mem_conjugatesOfSet_iff,Set.mem_singleton_iff,exists_eq_left,isConj_iff]

theorem Read.conjugates (d : Read Γ a) (hg : Label Γ g) :
    PermList Γ (fun i => ((a i).conjugates (g i)).map (a i).display.act) := by
  let n := fun i => (a i).order
  let y := fun z : Σ i, Fin (n i) => (a z.1).labels.rows.get z.2
  let l := d.lift n
  have hy := numbered (Γ := Γ) (fun i => (a i).labels)
  have hp := l.regularTable (l.mul (l.mul (g := y) (h := fun z => g z.1) hy (hg.liftFin n))
    (l.inv (g := y) hy))
  let f := fun i => ⇑(a i).display.act ∘ fun z : (a i).G => z * g i * z⁻¹
  apply Word.congr (Atom.Probe.mapTables (l := fun i => (a i).labels.rows) f d.order hp)
  exact fun i => congrArg (Codec.permutation _).list.put List.map_map.symm

theorem Read.hull (d : Read Γ a) (hg : Label Γ g) :
    Member Γ (a := a) (fun i => Detect.hull (g i)) :=
  Member.generated d (fun i => (a i).conjugates (g i)) (d.conjugates hg)
    (fun i => (a i).generatedHull (g i))
end Local

end Node

end GI.LogSquared.FrameRAM
end
