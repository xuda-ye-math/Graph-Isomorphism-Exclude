module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Input
public import Isomorphism.First.Caller.Direct.Joint
public import GIMachine.First.Factor.Batch
public import GIMachine.First.Factor.Transport.Projection
public import GIMachine.First.Direct.Coordinate.Seed

@[expose] public section

/-!
# The numbered section for a nonabelian first factor

Lift the empty list and the computed normal-factor generators through
the same ordered presentation. The resulting lower and upper lists
are the lists used by the direct job. Its single orbit allows the
first seed to be read without a choice of orbit representatives.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.Tables GI.Tables.Fixed
open GI.Graph.FirstPlans.Frame.Layers (packet)
open GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian (sectionData)

variable {r : Rates} {a : ℕ} {α : Type} {Γ : Context α} {z : α → Scene r a}

abbrev Scene.joint (x : Scene r a) (h : ¬ IsMulCommutative x.factor.U) :=
  sectionData x.y x.factor h

theorem Scene.single (x : Scene r a) (h : ¬ IsMulCommutative x.factor.U) :
    (x.joint h).orbits.count = 1 := by
  let w := x.joint h
  have one (b : Fin w.orbits.count) : b = w.a := First.Direct.singleton x.y x.factor h b
  have pos : 0 < w.orbits.count := Nat.lt_of_le_of_lt (Nat.zero_le _) w.a.isLt
  change w.orbits.count = 1
  by_contra ne
  have two : 1 < w.orbits.count := by omega
  have same := (one ⟨0,pos⟩).trans (one ⟨1,two⟩).symm
  exact Nat.zero_ne_one (congrArg Fin.val same)

theorem Visible.sectionData (v : Visible Γ z) (h : ∀ i, ¬ IsMulCommutative (z i).factor.U) :
    First.Direct.Given Γ (fun i => (z i).joint (h i)) := by
  have data := Restrict.columns_word
    (t := fun i => packet (z i).base (z i).act (z i).grid) v.adjusted
  refine ⟨v.size,v.rows,data,?_,?_,fun i => (z i).single (h i)⟩
  · apply (Factor.generators_word v.size v.rows data v.gens).congr
    exact fun i => congrArg (Tables.Packet.columnCodec (z i).s (z i).degree).list.put
      (Factor.generators_eq (z i).task.projection (z i).factor.gens).symm
  · apply (Factor.generators_word v.size v.rows data
      (Image.PermList.empty (fun i => (z i).degree))).congr
    exact fun i => congrArg (Tables.Packet.columnCodec (z i).s (z i).degree).list.put
      (Factor.generators_eq (z i).task.projection []).symm

end GI.Quartic.TableRAM.Primitive

