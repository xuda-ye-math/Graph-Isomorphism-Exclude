module

public import GIE.Records.Pack

@[expose] public section

/-! # Computing binary totals and retaining exactly the positive keys -/

noncomputable section
namespace GIE.Records

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv

open Weighted GI.RAM.First.Quartic.Inflation.Affine.Principal

def markWord (m : Mark) := pair m.1 (Binary.code m.2)

variable {α : Type} {Γ : Context α} {u : α → ℕ} {a b : ∀ i, Row (u i)}
  {L : ∀ i, List (Row (u i))}

abbrev Given (Γ : Context α) {u : α → ℕ} (L : ∀ i, List (Row (u i))) :=
  Wire.Records Γ (fun _ => Weighted.word roster) L

structure Read (Γ : Context α) {u : α → ℕ} (a : ∀ i, Row (u i)) : Prop where
  name : SetWord Γ (fun i => (a i).key)
  tag : Word Γ (fun i => (a i).tag)
  weight : Word Γ (fun i => Binary.code (a i).weight)

theorem read (h : Word Γ (fun i => word roster (a i))) : Read Γ a := by
  obtain ⟨x,t⟩ := readPair h
  exact ⟨x,(readPair t).1,(readPair t).2⟩

theorem Read.write (h : Read Γ a) : Word Γ (fun i => word roster (a i)) :=
  writePair h.name (writePair h.tag h.weight)

theorem Read.liftFin (h : Read Γ a) (m : α → ℕ) : Read (Γ.bindFin m) (fun z => a z.1) :=
  read (h.write.liftFin m)

theorem entry (h : Given Γ L) :
    Read (Γ.bindFin fun i => (L i).length) (fun z => (L z.1).get z.2) :=
  read h.entries

theorem contribution_word (x : Read Γ a) (y : Read Γ b) :
    Word Γ (fun i => Binary.code (contribution (b i).tag (b i).key (a i))) := by
  have same : Num Γ (fun i => bit ((a i).key = (b i).key)) := (equal_num x.name y.name).congr
    (fun i => congrArg bit (propext (roster_injective (u i)).eq_iff))
  apply (Word.iteEq (bit_and (equal_num x.tag y.tag) same) (Num.const Γ 1)
    x.weight (Word.const Γ (Binary.code 0))).congr
  intro i
  simp only [bit_eq,contribution,apply_ite Binary.code]

theorem mass_word (h : Given Γ L) (x : Read Γ a) :
    Word Γ (fun i => Binary.code (mass (L i) (a i).tag (a i).key)) :=
  sum_map (l := L) (fun i => contribution (a i).tag (a i).key) h.count
    (contribution_word (entry h) (x.liftFin _))

theorem label_word (h : Given Γ L) (x : Read Γ a) :
    Word Γ (fun i => markWord (mark (L i) (a i))) :=
  writePair x.tag (mass_word h x)

theorem labels_word (h : Given Γ L) :
    Wire.Records Γ (fun _ => markWord) (fun i => labels (L i)) :=
  h.map (fun i => mark (L i)) (label_word (h.liftFin _) (entry h))

theorem positive (h : Given Γ L) :
    Given Γ (fun i => (L i).filter (fun a => decide (mass (L i) a.tag a.key ≠ 0))) := by
  refine h.filter (fun i a => mass (L i) a.tag a.key ≠ 0) ?_
  exact bit_not (equal_bits (mass_word (h.liftFin _) (entry h)) (Word.const _ (Binary.code 0)))

end GIE.Records
