module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Fields
public import Isomorphism.First.Quartic.Ordinary.LayerPair.Packet
public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Owner
public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Cursor

@[expose] public section

/-!
# Recovering the lifted generators at a specified slot

Read the selected row of the installed register. Its final entries are
the relations of the cover. The remaining first components are the
lifts, in their original order and with all repetitions retained.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.Large.Linear.Jobs.Transport.Cursor

open GI.RAM GI.RAM.Formula GI.RAM.First.Restrict

theorem indexed {α : Type} {Γ : Context α} {m : α → ℕ}
    {X : α → Type} {c : ∀ i, Codec (X i)} {r : Cursor}
    (hc : ∀ i, r.Accepts (c i)) (l : ∀ i, Fin (m i) → X i)
    (h : Word Γ (fun i => (c i).list.put (List.ofFn (l i))))
    (j : ∀ i, Fin (m i)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (c i).put (l i (j i))) := by
  have hw := r.many h hj
  apply (before_word hw (r.word hw)).congr
  intro i
  have he := Skips.record (hc i) (l i) [] (j i)
  rw [List.append_nil] at he
  exact he

end GI.Quartic.Large.Linear.Jobs.Transport.Cursor

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First GI.RAM.First.Image GI.RAM.FrameTable

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}

private theorem prefixFirst {n m : α → ℕ} (hn : Num Γ n)
    {l : ∀ i, List (Perm (n i) × Perm (n i))} (h : Scan.Batch Γ l)
    (hm : Num Γ m) (hle : ∀ i, m i ≤ (l i).length) :
    PermList Γ (fun i => ((l i).map Prod.fst).take (m i)) := by
  let xs := fun i => (l i).take (m i)
  have len : Num Γ (fun i => (xs i).length) :=
    hm.congr fun i => (List.length_take_of_le (hle i)).symm
  simp_rw [← List.map_take]
  apply Atom.Probe.mapTables (l := xs) (fun _ => Prod.fst) len
  let k := fun i => (xs i).length
  let idx : ∀ z : Σ i, Fin (k i), Fin (l z.1).length :=
    fun z => ⟨z.2.val,z.2.isLt.trans_le (List.length_take_le' ..)⟩
  have read := ((h.liftFin k).get (hn.liftFin k) (hn.liftFin k)
    (i := idx) (Num.finIndex Γ k)).left
  apply Word.congr read
  intro z
  simp only [xs,idx,List.get_eq_getElem,List.getElem_take]

private theorem lifted_eq {d : ℕ} {j : Internal d} (F : Frame j) (i : Fin F.m) :
    ((lookupList F i).map Prod.fst).take ((lookupList F i).length-j.cover.relations.length)
      = (F.coverGens i).map j.cover.group.subtype := by
  have h : F.rels.length = j.cover.relations.length := by
    simpa only [relations,List.length_map] using
      (congrArg List.length (relations_eq F)).symm
  rw [lookup_eq,List.length_append,List.length_map,List.length_map,h,
    Nat.add_sub_cancel,List.map_append,List.map_map]
  rw [List.take_append_of_le_length (by simp),List.take_of_length_le (by simp),
    Frame.coverGens,List.map_map]
  rfl

namespace Fields

variable (h : Fields Γ u)

include h

theorem parts : Word Γ (fun i => Promotion.key (u i).x.F.owner) ∧
    Word Γ (fun i => installedVector (u i).x.F) ∧
    Word Γ (fun i => (u i).x.u.payload.encode) := by
  obtain ⟨k,r⟩ := GI.RAM.Quartic.Aligned.Common.Fields.split
    (w := fun i => Promotion.key (u i).x.F.owner)
    (tail := fun i => Driver.frame (installedVector (u i).x.F) ++
      (u i).x.u.payload.encode) h.frame
  exact ⟨k,GI.RAM.Quartic.Aligned.Common.Fields.split r⟩

theorem parsed : Engine.Input Γ (fun i => ⟨(u i).a.d,(u i).a.hd,(u i).x.u⟩) :=
  Engine.parse h.parts.2.2

theorem size : Num Γ (fun i => (u i).x.u.degree) := h.parsed.n

theorem slots : Num Γ (fun i => (u i).x.F.m) := Layers.Visible.slots h.parts.1

theorem lifted (j : ∀ i, Fin (u i).x.F.m) (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => ((u i).x.F.coverGens (j i)).map (u i).x.u.cover.group.subtype) := by
  have row : Scan.Batch Γ (fun i => lookupList (u i).x.F (j i)) := by
    apply Jobs.Transport.Cursor.indexed
      (c := fun i => (Tables.Packet.columnCodec (u i).x.u.degree (u i).x.u.degree).list)
      (fun i => ((Jobs.Transport.Cursor.perm (u i).x.u.degree).pair
        (Jobs.Transport.Cursor.perm (u i).x.u.degree)).list)
      (fun i => lookupList (u i).x.F) h.parts.2.1 j hj
  have hr : Num Γ (fun i => (u i).x.u.cover.relations.length) :=
    h.parsed.relations.count.congr fun _ => List.length_map _
  apply Word.congr (prefixFirst h.size row (row.count.sub hr) (fun _ => Nat.sub_le ..))
  intro i
  exact congrArg (Codec.permutation _).list.put (lifted_eq (u i).x.F (j i))

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
