module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Orbit

@[expose] public section

/-!
# Translating between orbit order and the projection indices
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Split

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Scene

variable (x : Scene)

abbrev ordinal (i : x.I) : Fin x.roster.length :=
  ⟨_,List.idxOf_lt_length_of_mem (Script.labels_full x.A x.S x.base i)⟩

theorem ordinal_get (i : x.I) : x.roster.get (x.ordinal i) = i :=
  List.idxOf_get _

theorem get_index {i : x.I} {j : Fin x.roster.length} (h : x.roster.get j = i) :
    x.ordinal i = j := by
  apply (Script.labels_nodup x.A x.S x.base).get_inj_iff.mp
  exact (x.ordinal_get i).trans h.symm

abbrev position (j : Fin x.roster.length) : Fin x.reps.length :=
  j.cast (List.length_map (x.orbit.act x.base))

theorem name (j : Fin x.roster.length) :
    x.moved x.base (x.reps.get (x.position j)) = x.roster.get j := by
  have get {A B : Type} (l : List A) (f : A → B) (k : Fin (l.map f).length) :
      f (l.get (k.cast (List.length_map f))) = (l.map f).get k := by
    simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]
  exact get x.reps (x.orbit.act x.base) j

end Scene

namespace Input

variable {α β : Type} {Γ : Formula.Context α} {x : α → Scene} (h : Input Γ x)

include h

theorem rosterSize : Num Γ (fun i => (x i).roster.length) :=
  h.size.congr fun i => (x i).length.symm

theorem name (i : ∀ a, Fin (x a).roster.length) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => ((x a).roster.get (i a)).val) := by
  let q := fun a => (x a).base
  have zero : Num Γ (fun a => (q a).val) := Num.const _ 0
  have reps := (h.transversal q zero (fun a => (x a).N.gens) h.data.columns.gens).1
  let g := fun a => (x a).reps.get ((x a).position (i a))
  have hg := Atom.Probe.get (l := fun a => (x a).reps) (f := fun a => (x a).carrier)
    reps h.data.degree (i := fun a => (x a).position (i a)) hi
  exact (h.move q g zero hg).congr (fun a => congrArg Fin.val ((x a).name (i a)))

theorem point (i : ∀ a, (x a).I) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => ((x a).point (i a)).val) :=
  h.name (fun a => (i a).cast (x a).length.symm) hi

theorem ordinal (i : ∀ a, (x a).I) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => ((x a).ordinal (i a)).val) := by
  let n := fun a => (x a).roster.length
  have compare := First.Quartic.LabelScheme.bit_eq_num
    ((h.liftFin n).name Sigma.snd (Num.finIndex Γ n)) (hi.liftFin n)
  apply Image.firstFin h.rosterSize (p := fun a j => ((x a).roster.get j).val = (i a).val)
    compare (fun a => (x a).ordinal (i a))
  · exact fun a => congrArg Fin.val ((x a).ordinal_get (i a))
  intro a j hlt he
  exact (ne_of_lt hlt) (congrArg Fin.val ((x a).get_index (Fin.ext he)).symm)

theorem base : Word Γ (fun a => Codec.nat.put (label (x a).attachment (x a).base)) :=
  (h.ordinal (fun a => (x a).base) (Num.const _ 0)).put

theorem projectors : Word Γ (fun a => Codec.nat.list.list.list.put (Jobs.projectors (x a).attachment)) := by
  let n := fun a => (x a).roster.length
  apply Jobs.Transport.Cursor.pack (c := fun _ => Codec.nat.list.list)
    (fun a => (x a).roster) (fun a i => linearRows (x a).N ((x a).S.cut i)) h.rosterSize
  have hh := h.liftFin n
  apply (hh.cut (fun z => (x z.1).roster.get z.2) (hh.name Sigma.snd (Num.finIndex Γ n))).congr
  intro z
  simp only [Presentation.encoded,GI.RAM.Quartic.Elimination.rows,List.map_map,linearRows]
  rfl

end Input

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Split
