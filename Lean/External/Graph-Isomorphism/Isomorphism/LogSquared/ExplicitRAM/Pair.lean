module

public import Isomorphism.LogSquared.ExplicitRAM.Table

@[expose] public section

/-!
# Two stationary rows retain both intersection constraints
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Quartic.Large.Linear.Jobs.Transport

variable {α β : Type} {Γ : Context α} {v n : α → ℕ} {c : ∀ i, Cover (Fin (v i))}

variable {d : α → ℕ} {a b : ∀ i, GeneratorCoset (c i).group}

theorem Given.stationary (h : Given Γ c) :
    Scan.Batch Γ (fun i => Wire.paired (c i) (still (c i))) := by
  let l := fun i => (c i).generators
  have len : Num Γ (fun i => (l i).length) := h.gens.count.congr (fun _ => List.length_map _)
  have L := mapped (l := l) (fun i => (c i).group.subtype) h.degree h.gens
  have R := Scan.Table.identity (Num.const (Γ.bindFin fun i => (l i).length) 2)
  have H := Restrict.flatMap_word (l := l) (f := fun i x =>
    (Tables.Packet.columnCodec (v i) 2).put ((c i).group.subtype x,1)) len (Word.append L R)
  apply Word.congr (len.put.append H)
  intro i
  simp only [Wire.paired,Codec.list,List.length_map,List.flatMap_map]
  rfl

theorem diagonalCells (ha : Word Γ (fun i => output (c i) (some (a i))))
    (hb : Word Γ (fun i => output (c i) (some (b i)))) :
    Cells Γ c (fun i => twoCells (a i) (b i)) := by
  intro β Δ f k hk r s hr hs
  have row := Word.iteEq hr (Num.const _ 0) (ha.pull f k hk) (hb.pull f k hk)
  apply (Word.iteEq hr hs row (Word.bit _ false)).congr
  intro i
  simp only [twoCells,Fin.val_inj,Fin.val_eq_zero_iff]
  split_ifs <;> rfl

theorem Given.pair (h : Given Γ c)
    (hw : Word Γ (fun i => body (c i) (.intersection (a i) (b i)))) :
    Word Γ (fun i => packet (d i) (c i) (.intersection (a i) (b i))) := by
  let raw := fun (z : ∀ i, GeneratorCoset (c i).group) i =>
    (Payload.cosetCodec (v i)).put ((z i).project (c i).group.subtype)
  have hu : Word Γ (fun i => raw a i ++ raw b i) := by
    apply (hw.drop (Num.const _ 1)).congr
    intro i
    simp only [body,List.append_assoc]
    rfl
  obtain ⟨ha,hb⟩ := Cursor.cut (x := fun i => (a i).project (c i).group.subtype)
    (tail := raw b) (fun i => Cursor.coset (v i)) hu
  exact h.assemble (d := d) (ρ := fun i => still (c i)) (law := fun i => pair_law (a i) (b i))
    (u := fun i => twoCells (a i) (b i)) (Num.const _ 2) h.stationary
    (diagonalCells (a := a) (b := b) ((Word.bit _ true).append ha) ((Word.bit _ true).append hb))

end GI.LogSquared.Explicit.Wire
end
