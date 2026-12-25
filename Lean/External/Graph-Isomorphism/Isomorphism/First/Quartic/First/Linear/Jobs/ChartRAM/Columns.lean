module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Read
public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Lists
public import GIMachine.First.Image.Lists

@[expose] public section

/-!
# Recovering chart actions with a common generator order

The first column acts on the full cover, the second on the top and
the third on row slots. Position zero is reserved for unowned points.
All columns are obtained at the same indices in the stored generator
list. No faithful representation of the abstract quotient is read.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Quartic.Large.Linear.Jobs.Transport

namespace Query

variable (q : Query)

abbrev full := q.B.map q.cover
abbrev image (g : q.H) := q.top (q.C.top g)
abbrev tops := q.B.map q.image
abbrev shifts (g : q.H) := q.C.rows.map (fun i => slot q.C (q.L.slots g (some i)))
abbrev actions := q.B.map q.shifts

end Query

structure Columns {α : Type} (Γ : Context α) (X : α → Query) : Prop where
  full : PermList Γ (fun a => (X a).full)
  tops : PermList Γ (fun a => (X a).tops)
  actions : Word Γ (fun a => Codec.nat.list.list.put (X a).actions)

namespace Data

variable {α : Type} {Γ : Context α} {X : α → Query}

theorem degree (h : Data Γ X) : Num Γ (fun a => (X a).n) :=
  Restrict.get_num (xs := fun a => (X a).header) h.header (i := fun _ => ⟨0,by simp [Query.header]⟩)
    (Num.const Γ 0)

theorem topDegree (h : Data Γ X) : Num Γ (fun a => (X a).s) :=
  Restrict.get_num (xs := fun a => (X a).header) h.header (i := fun _ => ⟨1,by simp [Query.header]⟩)
    (Num.const Γ 1)

theorem copies (h : Data Γ X) : Num Γ (fun a => (X a).copies) :=
  Restrict.get_num (xs := fun a => (X a).header) h.header (i := fun _ => ⟨2,by simp [Query.header]⟩)
    (Num.const Γ 2)

theorem rowCount (h : Data Γ X) : Num Γ (fun a => (X a).C.rows.length) :=
  Cursor.count (c := fun _ => Codec.nat)
    (fun a => (X a).C.rows) (fun a i => slot (X a).C (some i)) h.indices

theorem count (h : Data Γ X) : Num Γ (fun a => (X a).B.length) :=
  Cursor.count (c := fun a => rowCodec (X a).n (X a).s)
    (fun a => (X a).B) (fun a => chartRow (X a).C (X a).L (X a).top) h.rows

theorem coset (h : Data Γ X) :
    PermList Γ (fun a => (X a).second.generators) ∧
    Scan.Table Γ (fun a => (X a).second.rep) :=
  Cursor.cut (x := fun a => (X a).second.generators)
    (tail := fun a => (Codec.permutation (X a).n).put (X a).second.rep)
    (fun a => (Cursor.perm (X a).n).list) h.second

private theorem parts (g : ∀ a, (X a).H)
    (hw : Word Γ (fun a => (rowCodec (X a).n (X a).s).put
      (chartRow (X a).C (X a).L (X a).top (g a)))) :
    Word Γ (fun a => (Codec.permutation (X a).n).put ((X a).cover (g a))) ∧
    Word Γ (fun a => (Codec.permutation (X a).s).put ((X a).image (g a))) ∧
    Word Γ (fun a => Codec.nat.list.put ((X a).shifts (g a))) := by
  change Word Γ (fun a =>
    (Codec.permutation (X a).n).put ((X a).cover (g a)) ++
    ((Codec.permutation (X a).s).put ((X a).image (g a)) ++
      Codec.nat.list.put ((X a).shifts (g a)))) at hw
  obtain ⟨hg,h₁⟩ := Cursor.cut (x := fun a => (X a).cover (g a))
    (fun a => Cursor.perm (X a).n) hw
  obtain ⟨ht,hs⟩ := Cursor.cut (x := fun a => (X a).image (g a))
    (fun a => Cursor.perm (X a).s) h₁
  exact ⟨hg,ht,hs⟩

theorem columns (h : Data Γ X) : Columns Γ X := by
  let l := fun a => (X a).B
  have he := Cursor.entries (c := fun a => rowCodec (X a).n (X a).s)
    l (fun a => chartRow (X a).C (X a).L (X a).top)
    (fun a => row_ok (X a).n (X a).s) h.rows
  obtain ⟨hg,ht,hs⟩ := parts (Γ := Γ.bindFin fun a => (l a).length) (X := fun z => X z.1)
    (fun z => (l z.1).get z.2) he
  exact ⟨Cursor.pack (c := fun a => Codec.permutation (X a).n)
           l (fun a => (X a).cover) h.count hg,
         Cursor.pack (c := fun a => Codec.permutation (X a).s)
           l (fun a => (X a).image) h.count ht,
         Cursor.pack (c := fun _ => Codec.nat.list)
           l (fun a => (X a).shifts) h.count hs⟩

end Data
end GI.Quartic.Large.Linear.Jobs.ChartRAM
