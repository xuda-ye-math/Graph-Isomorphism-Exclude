module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Chart

@[expose] public section

/-!
# The numbered row labels and their owners

On a top point the distinguished slot is zero. Every point in row
`i` has the positive slot `i+1`. The same convention is used by the
list of row labels and by the action on these labels.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Affine.Chart

open GI.Abelian.Types GI.Abelian.Types.Masking GI.Abelian.Types.Projection.Rows
open GI.Abelian.Preliminary
open AttachRAM.Segments

namespace Query

variable (q : Query) (h : q.a.gate)

theorem rowOrder : (q.C h).rows = List.ofFn q.position := by
  apply List.ext_get
  · rw [List.length_ofFn]
    exact labels_exact q.a
  intro i h₁ h₂
  rw [List.get_ofFn]
  let t : Fin q.count := ⟨i,by simpa only [List.length_ofFn] using h₂⟩
  have he := AttachmentOrder.read (q.position t)
  change (labels q.a).get ((q.orderIndex (q.position t)).cast _) = q.position t at he
  rw [show q.orderIndex (q.position t) = t from q.orderIndex.apply_symm_apply t] at he
  exact he

abbrev owner (i : Fin q.chartDegree) := slot (q.C h) ((q.L h).owner i)

abbrev moving (g : q.Cover) (i : q.a.labels) :=
  slot (q.C h) ((q.L h).slots g (some i))

theorem moving_eq (g : q.Cover) (i : q.a.labels) :
    q.moving h g i = label q.a (q.topBlocks.act i ((q.θ h g)⁻¹)) + 1 := rfl

end Query

namespace Data

variable {α : Type} {Γ : Formula.Context α} {x : α → Query} (h : Data Γ x)

include h

variable (valid : ∀ a, (x a).a.gate)

theorem chartIndices : Word Γ (fun a => Codec.nat.list.put
    (((x a).C (valid a)).rows.map fun i => slot ((x a).C (valid a)) (some i))) := by
  let n := fun a => (x a).count
  have ha := Word.vector h.count (f := fun _ i => i.val+1)
    ((Num.finIndex Γ n).add (Num.const _ 1))
  apply ha.congr
  intro a
  rw [(x a).rowOrder,List.map_ofFn]
  apply congrArg Codec.nat.list.put
  exact congrArg List.ofFn (funext fun i =>
    (congrArg (· + 1) ((x a).label_position i)).symm)

theorem chartOwners : Word Γ (fun a =>
    Codec.nat.list.put (List.ofFn ((x a).owner (valid a)))) := by
  let n := fun a => (x a).count
  let w := fun a => (x a).width
  let f := fun a y => Codec.nat.put ((x a).owner (valid a) y)
  have hf := tabulate (m := fun a => (x a).dimension) (n := n) (w := w) f
    h.jointDegree h.count h.parent.support
    ((Num.const _ 0).put.congr (fun z => congrArg Codec.nat.put
      ((x z.1).owner_left (valid z.1) z.2).symm))
    ((((Num.finIndex Γ n).add (Num.const _ 1)).liftFin (fun z => w z.1)).put.congr
      (fun z => congrArg Codec.nat.put ((x z.1.1).owner_right (valid z.1.1) z.1.2 z.2).symm))
  apply (h.chartDegree.put.append hf).congr
  intro a
  change _ = Codec.nat.put (List.ofFn ((x a).owner (valid a))).length ++
    (List.ofFn ((x a).owner (valid a))).flatMap Codec.nat.put
  rw [List.length_ofFn,List.flatMap_def,List.map_ofFn]
  rfl

theorem chartMotion (g : ∀ a, (x a).Cover)
    (hg : Scan.Table Γ (fun a => (g a).val)) :
    Word Γ (fun a => Codec.nat.list.put
      (((x a).C (valid a)).rows.map ((x a).moving (valid a) (g a)))) := by
  let n := fun a => (x a).count
  let r := fun a => ((x a).θ (valid a) (g a))⁻¹
  have hr : Scan.Table Γ (fun a => (r a).val) :=
    (h.readout valid g hg).inv h.jointDegree
  have hs := (h.liftFin n).next (fun z => r z.1) (hr.liftFin n)
    (fun z => (x z.1).position z.2)
    ((Num.finIndex Γ n).congr (fun z => ((x z.1).label_position z.2).symm))
  have hq := Word.vector h.count
    (f := fun a i => (x a).moving (valid a) (g a) ((x a).position i))
    (hs.add (Num.const _ 1))
  apply hq.congr
  intro a
  rw [(x a).rowOrder,List.map_ofFn]
  rfl

end Data

end GI.Quartic.Large.Linear.Jobs.Join
