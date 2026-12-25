module

public import GIE.Backend.Translate
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply
public import GIMachine.First.Image.Operations

@[expose] public section

/-! # Conjugating the generators and translating the representative -/

namespace GIE.Cells

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]

theorem shift_word (u : ∀ i, G i →* Perm (n i)) (f : ∀ i, H i →* G i)
    (a b : ∀ i, G i) (z : ∀ i, Option (GeneratorCoset (H i)))
    (hn : Num Γ n) (ha : Scan.Table Γ (fun i => u i (a i)))
    (hb : Scan.Table Γ (fun i => u i (b i)))
    (hz : Word Γ (fun i => Solvable.reply ((u i).comp (f i)) (z i))) :
    Word Γ (fun i => Solvable.reply (u i) ((z i).map (shift (f i) (a i) (b i)))) := by
  let v := fun i => (u i).comp (f i)
  obtain ⟨hl,hy⟩ := Solvable.parts v z hn hz
  have ht := Solvable.absent v z hz
  have hu := PermList.conjugates hl (ha.inv hn) hn
  have hw := ((ha.inv hn).mul hy hn).mul hb hn
  apply (Word.iteEq ht (Num.const Γ 1) (Word.bit Γ false)
    ((Word.bit Γ true).append (Word.append hu hw))).congr
  intro i
  dsimp only
  cases z i with
  | none => rw [ite_eq_left (bit_true rfl)]; rfl
  | some r =>
    rw [ite_eq_right (mt (bit_eq _).mp (Option.some_ne_none r))]
    simp only [Solvable.reply,shift,Option.map_some,Solvable.generators,
      Solvable.representative,Option.getD_some,GeneratorCoset.project,Payload.cosetCodec,
      Codec.pair,Codec.option,Codec.via,List.map_map,MonoidHom.comp_apply,map_mul,
      map_inv,inv_inv,Function.comp_def,v]
    rfl

end GIE.Cells
