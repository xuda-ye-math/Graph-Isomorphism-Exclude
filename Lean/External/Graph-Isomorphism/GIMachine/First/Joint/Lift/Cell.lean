module

public import GIMachine.First.Align.Coset
public import GIMachine.First.Factor.Batch
public import GIMachine.First.Factor.Transport.Projection
public import GIReduce.Table.Fixed.Joint.Cells

@[expose] public section

/-!
# Pulling a numbered cell back along a projection

The two visible columns suffice for lifting a representative and for
computing the ordered generators of a full preimage. Compression takes
place before the first column is extracted. The absent tag is preserved.
-/

noncomputable section

namespace GI.RAM.First.Joint.Lift

open Formula GI.Tables
open GI.Faithful (Perm Payload)

variable {s b : ℕ}

def coset (xs : Columns s b) (z : GeneratorCoset (Perm b)) : GeneratorCoset (Perm s) :=
  ⟨(Factor.generators xs z.generators).map Prod.fst, (Factor.lift xs z.rep).1⟩

def cell (xs : Columns s b) (c : Answer (Perm b)) : Answer (Perm s) := c.map (coset xs)

theorem cell_eq {H P : Type} [Group H] [Group P] {d : ℕ}
    (D : Fixed.Projection d s b H P) (c : Answer P) :
    cell (D.base.gens.map (Factor.visible D)) (c.map (GeneratorCoset.project D.target)) =
      (D.pull c).map (GeneratorCoset.project D.base.action) := by
  cases c with
  | none => rfl
  | some z =>
    change some (α := GeneratorCoset (Perm s))
      ⟨(Factor.generators (D.base.gens.map (Factor.visible D)) (z.generators.map D.target)).map
        Prod.fst, (Factor.lift (D.base.gens.map (Factor.visible D)) (D.target z.rep)).1⟩ = _
    rw [← Factor.generators_eq D, ← Factor.lift_eq D, List.map_map]
    rfl

section Formula

variable {α : Type} {Γ : Context α} {s b : α → ℕ}
    {xs : ∀ a, Columns (s a) (b a)} {z : ∀ a, GeneratorCoset (Perm (b a))}
    {c : ∀ a, Answer (Perm (b a))}

theorem unwrap_word (hb : Num Γ b)
    (hc : Word Γ (fun a => (Payload.cosetCodec (b a)).option.put (c a))) :
    Word Γ (fun a => (Payload.cosetCodec (b a)).put ((c a).getD ⟨[],1⟩)) := by
  have defaultWord := Word.append (Image.PermList.empty b (Γ := Γ)) (Scan.Table.identity hb)
  apply (hc.iteTop (hc.drop (Num.const _ 1)) defaultWord).congr
  intro a
  dsimp only
  cases c a <;> rfl

theorem read_word (hb : Num Γ b) (h : Word Γ (fun a => (Payload.cosetCodec (b a)).put (z a))) :
    Image.PermList Γ (fun a => (z a).generators) ∧ Scan.Table Γ (fun a => (z a).rep) := by
  have rep : Scan.Table Γ (fun a => (z a).rep) :=
    (Align.shift_word hb h).congr (fun a => Align.shift_eq (z a).generators (z a).rep)
  exact ⟨(Restrict.before_word h rep).congr (fun _ => Restrict.before_append _ _),rep⟩

theorem coset_word (hs : Num Γ s) (hb : Num Γ b) (hx : Scan.Batch Γ xs)
    (h : Word Γ (fun a => (Payload.cosetCodec (b a)).put (z a))) :
    Word Γ (fun a => (Payload.cosetCodec (s a)).put (coset (xs a) (z a))) := by
  obtain ⟨gens,rep⟩ := read_word hb h
  have lifted := Factor.generators_word hs hb hx gens
  have left := Atom.Probe.mapTables (l := fun a => Factor.generators (xs a) (z a).generators)
    (fun _ => Prod.fst) lifted.count (lifted.entries hs hb).left
  have shift := Factor.lift_word hs hb (Factor.pack_list hs hb hx) rep
  exact Word.append left (Factor.unpack hs hb shift).left

theorem cell_word (hs : Num Γ s) (hb : Num Γ b) (hx : Scan.Batch Γ xs)
    (hc : Word Γ (fun a => (Payload.cosetCodec (b a)).option.put (c a))) :
    Word Γ (fun a => (Payload.cosetCodec (s a)).option.put (cell (xs a) (c a))) := by
  have lifted := coset_word hs hb hx (unwrap_word hb hc)
  apply (hc.iteTop ((Word.bit Γ true).append lifted) (Word.bit Γ false)).congr
  intro a
  cases c a <;> rfl

end Formula

end GI.RAM.First.Joint.Lift
