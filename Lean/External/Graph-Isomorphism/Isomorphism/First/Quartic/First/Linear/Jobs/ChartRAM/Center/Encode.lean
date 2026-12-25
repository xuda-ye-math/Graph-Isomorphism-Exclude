module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Center.Twin

@[expose] public section

/-!
# Numbering the paired lists without an inverse

Ambient and relation lists are graphs, hence already consist of
valid pairs. The arbitrary left input instead undergoes a membership
test in the numbered paired subgroup. The return direction merely
changes the interpretation of the same two-block permutation.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Abelian.Preliminary.Centers

namespace Twin

variable (t : Twin)

theorem numbered (a : t.H) : t.square (t.read a) = t.H.subtype a :=
  Paired.numbered t.x.q t.Z a

theorem read_rows (s : List t.x.H) :
    (t.generators s).map t.read = Cover.graph s t.W := by
  apply Paired.read_pack
  rw [Paired.ambient_graph t.x.q t.Z t.W t.hw]
  exact inf_le_right

theorem numbered_rows (s : List t.H) :
    s.map t.H.subtype = (s.map t.read).map t.square := by
  rw [List.map_map]
  exact List.map_congr_left fun a _ => (t.numbered a).symm

theorem generators_eq (s : List t.x.H) :
    (t.generators s).map t.H.subtype = (Cover.graph s t.W).map t.square := by
  rw [t.numbered_rows,t.read_rows]

theorem relations_eq (s : List t.x.H) :
    (t.relations s).map t.H.subtype = (Cover.graph s t.x.C.invisible).map t.square := by
  rw [t.numbered_rows]
  exact congrArg (List.map t.square)
    (Paired.read_relations t.x.q t.Z t.x.C t.W t.hw s t.x.cut.denominator)

theorem top_eq :
    t.B.map t.top = (Cover.graph t.x.B t.W).map
      (fun a => t.x.Q.subtype (t.x.C.top a.1)) := by
  rw [← t.read_rows t.x.B,List.map_map]
  rfl

theorem member (a : t.x.H × t.x.H) :
    t.x.C.view.member t.W (a.1 * a.2⁻¹) ↔ t.square a ∈ listGroup (t.B.map t.H.subtype) := by
  rw [Paired.test_iff t.x.q t.Z t.x.C t.W t.hw,listGroup_map,t.gen,Subgroup.map_top,
    Subgroup.subtype_range]
  constructor
  · exact fun h => ⟨a,h,rfl⟩
  rintro ⟨b,hb,he⟩
  exact (Wreath.square_injective _ t.x.H.subtype_injective he : b = a) ▸ hb

open scoped Classical in
theorem enter_eq (a : t.x.H × t.x.H) :
    t.H.subtype (t.enter a) =
    if t.square a ∈ listGroup (t.B.map t.H.subtype) then t.square a else 1 := by
  unfold enter Paired.enter
  split
  · rename_i h
    rw [ite_eq_left ((t.member a).mp h)]
    rfl
  rename_i h
  rw [ite_eq_right (mt (t.member a).mpr h),map_one]

theorem restore_eq (r : Option (GeneratorCoset t.H)) :
    reply t.H.subtype r = reply t.square (r.map (GeneratorCoset.project t.read)) := by
  cases r with
  | none => rfl
  | some b =>
    simp only [reply,Option.map_some,GeneratorCoset.project,t.numbered_rows b.generators,t.numbered]

end Twin
end GI.Quartic.Large.Linear.Jobs.ChartRAM
