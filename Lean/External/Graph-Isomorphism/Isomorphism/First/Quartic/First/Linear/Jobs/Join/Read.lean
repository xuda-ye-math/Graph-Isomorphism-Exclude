module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Attachment
public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Read

@[expose] public section

/-!
# Reading the attachment of a homogeneous split

The vector prefix uses the same parser as every other child. The following
projectors, permutations of block indices and table of cosets all appear in
the orbit order of the chosen block. The parser uses no hidden ordering of
the labels and it preserves any data following the attachment.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open Jobs.Transport (Cursor)

structure Query where
  d : ℕ
  j : Internal d
  R : Frame j
  t : Raised.Plan
  e : ℕ
  a : GI.Faithful.Ordinary.Frame.Quartic.FullAttachment R t e

namespace Query

variable (q : Query)

abbrev child := q.a.parent

abbrev parent : Jobs.Transport.Query :=
  ⟨q.d,q.child.prime,q.child.points,q.child.frame,q.child.dim,q.child.width,
    q.child.top,q.child.problem,q.j.measure,q.child.pair.source,q.child.pair.target⟩

abbrev n := q.parent.n
abbrev base := label q.a q.a.base
abbrev cuts := projectors q.a
abbrev actions := blockImages q.a
abbrev cells := table q.a
abbrev roots := q.a.relations.map fun g => cover q.child.frame g.val
abbrev word := attachmentWord q.a

end Query

structure Data {α : Type} (Γ : Context α) (X : α → Query) : Prop where
  parent : Jobs.Transport.Data Γ (fun i => (X i).parent)
  base : Num Γ (fun i => (X i).base)
  cuts : Word Γ (fun i => Codec.nat.list.list.list.put (X i).cuts)
  actions : Word Γ (fun i => Codec.nat.list.list.put (X i).actions)
  cells : Word Γ (fun i => (Payload.cosetCodec (X i).n).option.list.list.put (X i).cells)
  roots : Word Γ (fun i => (Codec.permutation (X i).n).list.put (X i).roots)

namespace Data

variable {α : Type} {Γ : Context α} {X : α → Query} {tail : α → Bits}

theorem word (h : Data Γ X) : Word Γ (fun i => (X i).word) :=
  ((((h.parent.word.append h.base.put).append h.cuts).append h.actions).append h.cells).append h.roots

theorem read (hw : Word Γ (fun i => (X i).word ++ tail i)) : Data Γ X ∧ Word Γ tail := by
  simp only [Query.word,attachmentWord,List.append_assoc] at hw
  obtain ⟨hp,h₁⟩ := Jobs.Transport.Data.read (X := fun i => (X i).parent) hw
  have hb : Num Γ (fun i => (X i).base) := h₁.headField.congr (fun _ => field_zero _ _)
  obtain ⟨_,h₂⟩ := Cursor.cut (x := fun i => (X i).base) (fun _ => Cursor.nat) h₁
  obtain ⟨hc,h₃⟩ := Cursor.cut (x := fun i => (X i).cuts) (fun _ => Cursor.nat.list.list.list) h₂
  obtain ⟨ha,h₄⟩ := Cursor.cut (x := fun i => (X i).actions) (fun _ => Cursor.nat.list.list) h₃
  obtain ⟨ht,h₅⟩ := Cursor.cut (x := fun i => (X i).cells)
    (fun i => (Cursor.coset (X i).n).option.list.list) h₄
  obtain ⟨hr,h₆⟩ := Cursor.cut (x := fun i => (X i).roots)
    (fun i => (Cursor.perm (X i).n).list) h₅
  exact ⟨⟨hp,hb,hc,ha,ht,hr⟩,h₆⟩

theorem of_word (hw : Word Γ (fun i => (X i).word)) : Data Γ X :=
  (read (X := X) (hw.append (Word.const Γ []))).1

end Data
end GI.Quartic.Large.Linear.Jobs.Join
