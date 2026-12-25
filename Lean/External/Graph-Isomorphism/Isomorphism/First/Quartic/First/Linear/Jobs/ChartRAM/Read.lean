module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Chart
public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Cursor

@[expose] public section

/-!
# Reading the shared chart packet

Both preliminary paths use the same counted fields. We split the word at
the end of the request so a caller can keep a suffix on the same tape.
The abstract groups and their numberings index this assertion only.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM.Formula GI.Faithful GI.Abelian.Preliminary
open GI.Quartic.Large.Linear.Jobs.Transport

structure Query where
  H : Type
  Q : Type
  I : Type
  [group : Group H]
  [quotient : Group Q]
  [eq : DecidableEq I]
  n : ℕ
  s : ℕ
  C : Cover.Chart H Q I n
  L : C.Layout
  B : List H
  top : Q →* Perm s
  measure : ℕ
  copies : ℕ
  r : Request H

attribute [instance] Query.group Query.quotient Query.eq

def rowCodec (n s : ℕ) :=
  (Codec.permutation n).pair ((Codec.permutation s).pair Codec.nat.list)

namespace Query

variable (q : Query)

abbrev cover := q.C.view.ρ.toPerm
abbrev header := [q.n,q.s,q.copies]
abbrev indices := q.C.rows.map fun i => slot q.C (some i)
abbrev owners := List.ofFn fun y => slot q.C (q.L.owner y)
abbrev rows := q.B.map (chartRow q.C q.L q.top)
abbrev roots := q.C.roots.map q.cover
abbrev invisible := q.C.invisible.map q.cover
abbrev first := q.r.first.map q.cover
abbrev second := q.r.second.project q.cover
abbrev word := chartWord q.C q.L q.B q.top q.measure q.copies q.r

end Query

def rowCursor : Cursor :=
  Cursor.unary.list.pair (Cursor.unary.list.pair Cursor.unary.list)

theorem row_ok (n s : ℕ) : rowCursor.Accepts (rowCodec n s) :=
  (Cursor.perm n).pair ((Cursor.perm s).pair Cursor.nat.list)

structure Data {α : Type} (Γ : Context α) (X : α → Query) : Prop where
  measure : Num Γ (fun a => (X a).measure)
  header : Word Γ (fun a => Codec.nat.list.put (X a).header)
  indices : Word Γ (fun a => Codec.nat.list.put (X a).indices)
  owners : Word Γ (fun a => Codec.nat.list.put (X a).owners)
  rows : Word Γ (fun a => (rowCodec (X a).n (X a).s).list.put (X a).rows)
  roots : Word Γ (fun a => (Codec.permutation (X a).n).list.put (X a).roots)
  invisible : Word Γ (fun a => (Codec.permutation (X a).n).list.put (X a).invisible)
  first : Word Γ (fun a => (Codec.permutation (X a).n).list.put (X a).first)
  second : Word Γ (fun a => (Payload.cosetCodec (X a).n).put (X a).second)

namespace Data

variable {α : Type} {Γ : Context α} {X : α → Query} {tail : α → Bits}

theorem word (h : Data Γ X) : Word Γ (fun a => (X a).word) :=
  ((((((h.measure.put.append h.header).append h.indices).append h.owners).append h.rows).append
    h.roots).append h.invisible).append (h.first.append h.second)

theorem read (hw : Word Γ (fun a => (X a).word ++ tail a)) : Data Γ X ∧ Word Γ tail := by
  simp only [Query.word,chartWord,chartBase,List.append_assoc] at hw
  have hm : Num Γ (fun a => (X a).measure) := hw.headField.congr (fun _ => field_zero _ _)
  obtain ⟨_,h₁⟩ := Cursor.cut (x := fun a => (X a).measure) (fun _ => Cursor.nat) hw
  obtain ⟨hd,h₂⟩ := Cursor.cut (x := fun a => (X a).header) (fun _ => Cursor.nat.list) h₁
  obtain ⟨hi,h₃⟩ := Cursor.cut (x := fun a => (X a).indices) (fun _ => Cursor.nat.list) h₂
  obtain ⟨ho,h₄⟩ := Cursor.cut (x := fun a => (X a).owners) (fun _ => Cursor.nat.list) h₃
  obtain ⟨hg,h₅⟩ := Cursor.cut (x := fun a => (X a).rows)
    (fun a => (row_ok (X a).n (X a).s).list) h₄
  obtain ⟨hr,h₆⟩ := Cursor.cut (x := fun a => (X a).roots)
    (fun a => (Cursor.perm (X a).n).list) h₅
  obtain ⟨hu,h₇⟩ := Cursor.cut (x := fun a => (X a).invisible)
    (fun a => (Cursor.perm (X a).n).list) h₆
  change Word Γ (fun a => ((Codec.permutation (X a).n).list.put (X a).first ++
      (Payload.cosetCodec (X a).n).put (X a).second) ++ tail a) at h₇
  simp only [List.append_assoc] at h₇
  obtain ⟨hx,h₈⟩ := Cursor.cut (x := fun a => (X a).first)
    (fun a => (Cursor.perm (X a).n).list) h₇
  obtain ⟨hy,ht⟩ := Cursor.cut (x := fun a => (X a).second)
    (fun a => Cursor.coset (X a).n) h₈
  exact ⟨⟨hm,hd,hi,ho,hg,hr,hu,hx,hy⟩,ht⟩

theorem of_word (hw : Word Γ (fun a => (X a).word)) : Data Γ X :=
  (read (X := X) (hw.append (Word.const Γ []))).1

end Data
end GI.Quartic.Large.Linear.Jobs.ChartRAM
