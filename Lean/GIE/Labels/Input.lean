module

public import GIE.Labels.Reply
public import GIE.Machine.Records
public import GIE.Machine.Weights

@[expose] public section

/-! # Wire format for two weighted lists on an explicitly numbered boundary -/

namespace GIE.Labels

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Labels (pair readPair writePair readNat)

def Row.encode {b : ℕ} (x : Row b) : Bits :=
  pair x.color (pair (Quartic.Binary.code x.weight)
    (pair ((Codec.permutation b).list.put x.generators) ((Codec.permutation b).put x.rep)))

structure Instance where
  b : ℕ
  left : List (Row b)
  right : List (Row b)

def Instance.input (z : Instance) :=
  Codec.nat.put z.b ++ pair (Wire.records Row.encode z.left) (Wire.records Row.encode z.right)

def Instance.size (z : Instance) := z.input.length

theorem Instance.b_le (z : Instance) : z.b ≤ z.size := by
  unfold size input
  rw [List.length_append, Codec.nat_length]
  omega

/-- The solver pays for the entire encoding. Neither the number of rows nor
a binary multiplicity may enter the parameter factor. -/
def BoundarySolver (F : ℕ → ℕ) : Prop :=
  ∃ (p : Program) (c : ℕ), ∀ z : Instance,
    ∃ out, Correct z.left z.right out ∧
      RunsIn p z.input ((Codec.fullReply z.b).put out) (F z.b * (z.size + 2)^c)

variable {α : Type} {Γ : Context α} {b : α → ℕ}
  {r : (a : α) → Row (b a)} {X : (a : α) → List (Row (b a))}

structure ReadRow (Γ : Context α) {b : α → ℕ} (r : (a : α) → Row (b a)) : Prop where
  color : Word Γ (fun a => (r a).color)
  weight : Word Γ (fun a => Quartic.Binary.code (r a).weight)
  generators : PermList Γ (fun a => (r a).generators)
  rep : Scan.Table Γ (fun a => (r a).rep)

theorem read_row (h : Word Γ (fun a => (r a).encode)) : ReadRow Γ r := by
  obtain ⟨hc, hrest⟩ := readPair h
  obtain ⟨hw, hrest⟩ := readPair hrest
  obtain ⟨hg, hr⟩ := readPair hrest
  exact ⟨hc, hw, hg, hr⟩

theorem ReadRow.write (h : ReadRow Γ r) : Word Γ (fun a => (r a).encode) :=
  writePair h.color (writePair h.weight (writePair h.generators h.rep))

theorem ReadRow.liftFin (h : ReadRow Γ r) (k : α → ℕ) :
    ReadRow (Γ.bindFin k) (fun z => r z.1) :=
  ⟨h.color.liftFin k, h.weight.liftFin k, h.generators.liftFin k, h.rep.liftFin k⟩

abbrev ReadList (Γ : Context α) {b : α → ℕ} (X : (a : α) → List (Row (b a))) :=
  Wire.Records Γ (fun _ => Row.encode) X

theorem read_list (h : ReadList Γ X) :
    ReadRow (Γ.bindFin (fun a => (X a).length)) (fun z => (X z.1).get z.2) :=
  read_row h.entries

theorem read_input {z : α → Instance} (h : Word Γ (fun a => (z a).input)) :
    Num Γ (fun a => (z a).b) ∧ ReadList Γ (fun a => (z a).left) ∧
      ReadList Γ (fun a => (z a).right) :=
  ⟨(readNat h).1, readPair (readNat h).2⟩

end GIE.Labels
