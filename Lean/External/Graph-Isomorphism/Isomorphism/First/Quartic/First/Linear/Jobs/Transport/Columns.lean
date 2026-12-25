module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Read
public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Lists
public import GIMachine.First.Image.Lists

@[expose] public section

/-!
# The three permutation lists and the ordered linear action

Each generator occupies one variable-length row. Read its three
permutations in order and keep the remaining matrix as a separate word.
All four columns retain the same indexing by generator positions.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Transport

open GI.RAM.Formula GI.RAM.First GI.RAM.First.Image

namespace Query

variable (q : Query)

abbrev generators := q.N.gens.map (cover q.N)
abbrev tops := q.N.gens.map q.A.output
abbrev locals := q.N.gens.map q.A.localPart
abbrev matrix (g : q.N.G) := linearRows q.N (q.N.action.act g)
abbrev matrices := q.N.gens.map q.matrix

end Query

structure Columns {α : Type} (Γ : Context α) (X : α → Query) : Prop where
  gens : PermList Γ (fun a => (X a).generators)
  tops : PermList Γ (fun a => (X a).tops)
  locals : PermList Γ (fun a => (X a).locals)
  actions : Word Γ (fun a => Codec.nat.list.list.list.put (X a).matrices)

namespace Data

variable {α : Type} {Γ : Context α} {X : α → Query}

theorem prime (h : Data Γ X) : Num Γ (fun a => (X a).p) :=
  Restrict.get_num (xs := fun a => (X a).header) h.header (i := fun _ => ⟨0,by simp [Query.header]⟩)
    (Num.const Γ 0)

theorem degree (h : Data Γ X) : Num Γ (fun a => (X a).n) :=
  Restrict.get_num (xs := fun a => (X a).header) h.header (i := fun _ => ⟨1,by simp [Query.header]⟩)
    (Num.const Γ 1)

theorem support (h : Data Γ X) : Num Γ (fun a => (X a).w) :=
  Restrict.get_num (xs := fun a => (X a).header) h.header (i := fun _ => ⟨2,by simp [Query.header]⟩)
    (Num.const Γ 2)

theorem topDegree (h : Data Γ X) : Num Γ (fun a => (X a).v) :=
  Restrict.get_num (xs := fun a => (X a).header) h.header (i := fun _ => ⟨3,by simp [Query.header]⟩)
    (Num.const Γ 3)

theorem count (h : Data Γ X) : Num Γ (fun a => (X a).N.gens.length) :=
  Cursor.count (c := fun a => rowCodec (X a).n (X a).w (X a).v)
    (fun a => (X a).N.gens) (fun a => generator (X a).N (X a).A) h.rows

private theorem parts (g : ∀ a, (X a).N.G)
    (hw : Word Γ (fun a => (rowCodec (X a).n (X a).w (X a).v).put
      (generator (X a).N (X a).A (g a)))) :
    Word Γ (fun a => (Codec.permutation (X a).n).put (cover (X a).N (g a))) ∧
    Word Γ (fun a => (Codec.permutation (X a).v).put ((X a).A.output (g a))) ∧
    Word Γ (fun a => (Codec.permutation (X a).w).put ((X a).A.localPart (g a))) ∧
    Word Γ (fun a => Codec.nat.list.list.put ((X a).matrix (g a))) := by
  change Word Γ (fun a =>
    (Codec.permutation (X a).n).put (cover (X a).N (g a)) ++
    ((Codec.permutation (X a).v).put ((X a).A.output (g a)) ++
    ((Codec.permutation (X a).w).put ((X a).A.localPart (g a)) ++
      Codec.nat.list.list.put ((X a).matrix (g a))))) at hw
  obtain ⟨hg,h₁⟩ := Cursor.cut (x := fun a => cover (X a).N (g a))
    (fun a => Cursor.perm (X a).n) hw
  obtain ⟨ht,h₂⟩ := Cursor.cut (x := fun a => (X a).A.output (g a))
    (fun a => Cursor.perm (X a).v) h₁
  obtain ⟨hl,hm⟩ := Cursor.cut (x := fun a => (X a).A.localPart (g a))
    (fun a => Cursor.perm (X a).w) h₂
  exact ⟨hg,ht,hl,hm⟩

theorem columns (h : Data Γ X) : Columns Γ X := by
  let l := fun a => (X a).N.gens
  have he := Cursor.entries (c := fun a => rowCodec (X a).n (X a).w (X a).v) l (fun a => generator (X a).N (X a).A)
    (fun a => Cursor.row_ok (X a).n (X a).w (X a).v) h.rows
  obtain ⟨hg,ht,hl,hm⟩ := parts (Γ := Γ.bindFin fun a => (l a).length) (X := fun z => X z.1)
    (fun z => (l z.1).get z.2) he
  exact ⟨Cursor.pack (c := fun a => Codec.permutation (X a).n)
           l (fun a => cover (X a).N) h.count hg,
         Cursor.pack (c := fun a => Codec.permutation (X a).v)
           l (fun a => (X a).A.output) h.count ht,
         Cursor.pack (c := fun a => Codec.permutation (X a).w)
           l (fun a => (X a).A.localPart) h.count hl,
         Cursor.pack (c := fun _ => Codec.nat.list.list) l (fun a => (X a).matrix) h.count hm⟩

end Data
end GI.Quartic.Large.Linear.Jobs.Transport
