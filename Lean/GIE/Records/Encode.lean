module

public import GIE.Records.Totals

@[expose] public section

/-! # Shared labels are represented by their occurrence positions -/

noncomputable section
namespace GIE.Records

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv

open Weighted GI.RAM.First.Quartic.Inflation.Affine.Principal

variable {α : Type} {Γ : Context α} {u : α → ℕ}
  {L R : ∀ i, List (Row (u i))} {C : α → List Mark} {m : α → Mark}

abbrev Tags (Γ : Context α) (C : α → List Mark) :=
  Wire.Records Γ (fun _ => markWord) C

theorem equal_mark {b : α → Mark} (h : Word Γ (fun i => markWord (m i)))
    (k : Word Γ (fun i => markWord (b i))) : Num Γ (fun i => bit (m i = b i)) := by
  obtain ⟨s,t⟩ := readPair h
  obtain ⟨s',t'⟩ := readPair k
  exact (bit_and (equal_num s s') (equal_bits t t')).congr fun _ =>
    congrArg bit (propext Prod.ext_iff.symm)

theorem flag_word (hc : Tags Γ C) (h : Word Γ (fun i => markWord (m i))) :
    SetWord Γ (fun i => flag (C i) (m i)) := by
  apply SetWord.make hc.count
  apply (equal_mark (Γ := Γ.bindFin fun i => (C i).length) (m := fun z => (C z.1).get z.2) (b := fun z => m z.1)
    hc.entries (h.liftFin (fun i => (C i).length))).congr
  intro z
  simp [flag]

theorem support_word (hu : Num Γ u) (hc : Tags Γ C) (h : Given Γ L) :
    Listed Γ (fun i => coded (C i) (L i)) := by
  let r i := (L i).filter (fun a => decide (mass (L i) a.tag a.key ≠ 0))
  let n i := (r i).length
  have t := positive h
  have a := entry t
  have b := flag_word (Γ := Γ.bindFin n) (C := fun z => C z.1) (m := fun z => mark (L z.1) ((r z.1).get z.2))
    (hc.liftFin n) (label_word (h.liftFin n) a)
  have w := blocks_word (hu.liftFin n) (hc.count.liftFin n) a.name b
  have raw := t.map (B := fun i => Name (u i + (C i).length)) (g := fun _ => roster)
    (fun i a => pack (C i) a.key (mark (L i) a)) w
  exact raw.dedup (fun _ => roster_injective _)

theorem union_tags (h : Given Γ L) (k : Given Γ R) :
    Tags Γ (fun i => labels (L i) ++ labels (R i)) :=
  (labels_word h).append (labels_word k)

end GIE.Records
