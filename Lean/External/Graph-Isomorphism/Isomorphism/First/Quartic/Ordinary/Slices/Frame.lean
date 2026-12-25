module

public import Isomorphism.First.Quartic.Ordinary.Slices.Result
public import Isomorphism.First.Quartic.First.Linear.Visible
public import Isomorphism.Quartic.Model.Entry.Key
public import GIMachine.Quartic.Aligned.Common.Fields
public import GIMachine.First.Atom.Lift.Result

@[expose] public section

/-!
# Reading an ordinary kernel from a short request

The partition key supplies the slot count. The installed vector has a
first row at either kind of entry. Project its second coordinates and
remove the relation suffix before compressing the kernel generators.
-/

namespace GI.Quartic.Large.Linear.Engine.Slices

variable {phase : Phase}

open GI.RAM GI.RAM.Formula GI.Faithful GI.RAM.FrameTable

variable {α : Type} {Γ : Context α}

private theorem takePerms {n k : α → ℕ} {l : ∀ i, List (Perm (n i))}
    (hn : Num Γ n) (hk : Num Γ k) (hl : First.Image.PermList Γ l)
    (hle : ∀ i, k i ≤ (l i).length) :
    First.Image.PermList Γ (fun i => (l i).take (k i)) := by
  let body := fun i => ((l i).take (k i)).flatMap (Codec.permutation (n i)).put
  let tail := fun i => ((l i).drop (k i)).flatMap (Codec.permutation (n i)).put
  have hw : Word Γ (fun i => body i ++ tail i) := by
    apply hl.data.congr
    intro i
    rw [show body i ++ tail i = _ from List.flatMap_append.symm, List.take_append_drop]
  have ht : Word Γ tail := by
    apply (hw.afterFields ((hn.add (Num.const _ 1)).mul hk)).congr
    intro i
    have e := First.Restrict.after_perms ((l i).take (k i)) (tail i) 0
    rw [List.length_take_of_le (hle i), Nat.add_zero] at e
    exact e
  exact First.Image.PermList.build
    (hk.congr fun i => (List.length_take_of_le (hle i)).symm)
    ((First.Restrict.before_word hw ht).congr fun _ => First.Restrict.before_append _ _)

private theorem readFirst {n m : α → ℕ} (rows : ∀ i, Fin (m i) → Row (n i))
    (hm : ∀ i, 0 < m i) (hn : Num Γ n)
    (hv : Word Γ (fun i => (Tables.Packet.columnCodec (n i) (n i)).list.list.put
      (List.ofFn (rows i)))) :
    First.Scan.Batch Γ (fun i => rows i ⟨0, hm i⟩) := by
  let code := fun i => (Tables.Packet.columnCodec (n i) (n i)).list
  let tail := fun i => (List.ofFn (rows i)).tail.flatMap (code i).put
  have hw : Word Γ (fun i => (code i).put (rows i ⟨0, hm i⟩) ++ tail i) := by
    apply (hv.afterFields (Num.const _ 1)).congr
    intro i
    have e := List.drop_eq_getElem_cons (show 0 < (List.ofFn (rows i)).length by
      rw [List.length_ofFn]; exact hm i)
    rw [List.drop_zero, List.getElem_ofFn, List.drop_one] at e
    change afterFields (Codec.nat.put (List.ofFn (rows i)).length ++
      (List.ofFn (rows i)).flatMap (code i).put) 1 = _
    rw [First.Restrict.after_one, e, List.flatMap_cons]
  have ht : Word Γ tail := by
    apply (hw.afterFields ((((hn.add hn).add (Num.const _ 2)).mul hw.headField).add
      (Num.const _ 1))).congr
    intro i
    exact First.Restrict.skips_pairs _ _ (rows i ⟨0, hm i⟩) _
  exact (First.Restrict.before_word hw ht).congr fun _ => First.Restrict.before_append _ _

variable {x : α → Sample} {F : ∀ i, Ordinary.Frame (x i).j}

theorem fields (hF : Word Γ (fun i => shortWord (F i))) :
    Num Γ (fun i => (F i).m) ∧ Word Γ (fun i => installedVector (F i)) := by
  obtain ⟨hk,hr⟩ := GI.RAM.Quartic.Aligned.Common.Fields.split
    (w := fun i => Promotion.key (F i).owner)
    (tail := fun i => Driver.frame (installedVector (F i)) ++ (x i).j.payload.encode) hF
  exact ⟨hk.headField.congr (fun _ => field_zero _ _),
    (GI.RAM.Quartic.Aligned.Common.Fields.split hr).1⟩

theorem count (hF : Word Γ (fun i => shortWord (F i))) :
    Num Γ (fun i => (F i).m) := (fields hF).1

variable (hx : Given Γ x phase) (he : ∀ i, Entry (F i)) (hF : Word Γ (fun i => shortWord (F i)))

include hx he hF

theorem rootList : First.Image.PermList Γ (fun i => roots (F i)) := by
  have hm := fun i => (he i).slots_pos
  have row := readFirst (fun i => lookupList (F i)) hm hx.n (fields hF).2
  have hr : Num Γ (fun i => (x i).j.cover.relations.length) :=
    hx.relations.count.congr fun _ => List.length_map _
  have hp := First.Atom.Lift.project hx.n hx.n row
  have ht := takePerms hx.n (row.count.sub hr) hp (fun _ => by
    rw [List.length_map]; exact Nat.sub_le _ _)
  apply Word.congr ht
  intro i
  have h := decodeRoots_eq (hm i)
  rw [decodeRoots, rows, Option.bind_some, List.getElem?_eq_getElem
    (by rw [List.length_ofFn]; exact hm i), List.getElem_ofFn, Option.map_some] at h
  exact congrArg (Codec.permutation _).list.put (Option.some.inj h)

theorem goal : At Γ x (fun i => (F i).goal (x i).hd) := by
  exact @ofList phase α Γ x hx (fun i => (F i).kernel) (fun i => (F i).normal)
    (fun i => (F i).generators)
    (fun i => (F i).generated) (rootList hx he hF)

end GI.Quartic.Large.Linear.Engine.Slices
