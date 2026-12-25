module

public import GIE.Labels.Input
public import GIMachine.Quartic.Affine.Principal.Bits

@[expose] public section

/-! # A finite RAM formula for testing a candidate bijection -/

noncomputable section

namespace GIE.Labels

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme (bit_forall)
open GI.RAM.First.Quartic.Inflation.Affine.Principal (equal_num)
open GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {b : α → ℕ}
  {x y : (a : α) → Row (b a)} {X Y : (a : α) → List (Row (b a))}
  {f : (a : α) → Map (b a)}

theorem key_bit (hb : Num Γ b) (hx : ReadRow Γ x) (hy : ReadRow Γ y) (hf : Scan.Table Γ f) :
    Num Γ (fun a => bit (move (x a).key (f a) = (y a).key)) := by
  have color := equal_num hx.color hy.color
  have left := hx.generators.included hy.generators hb
  have right := hy.generators.included hx.generators hb
  have delta := (hx.rep.mul hf hb).mul (hy.rep.inv hb) hb
  have inside := hx.generators.member delta hb
  exact (bit_and color (bit_and left (bit_and right inside))).congr fun _ =>
    congrArg bit (propext (key_test ..).symm)

theorem contribution_word (hb : Num Γ b) (hx : ReadRow Γ x) (hy : ReadRow Γ y)
    (hf : Scan.Table Γ f) :
    Word Γ (fun a => Binary.code (contribution (x a) (f a) (y a).key)) := by
  have test := key_bit hb hx hy hf
  apply (Word.iteEq test (Num.const Γ 1) hx.weight (Word.const Γ (Binary.code 0))).congr
  intro a
  simp only [bit_eq, contribution, apply_ite Binary.code]

theorem score_word (hb : Num Γ b) (hX : ReadList Γ X) (hy : ReadRow Γ y)
    (hf : Scan.Table Γ f) :
    Word Γ (fun a => Binary.code (score (X a) (f a) (y a).key)) := by
  let k := fun a => (X a).length
  exact Wire.sum_map (l := X) (fun a x => contribution x (f a) (y a).key)
    hX.count (contribution_word (hb.liftFin k) (read_list hX) (hy.liftFin k) (hf.liftFin k))

theorem scores_equal (hb : Num Γ b) (hX : ReadList Γ X) (hY : ReadList Γ Y)
    (hf : Scan.Table Γ f) :
    Num Γ (fun a => bit (∀ y ∈ Y a, score (X a) (f a) y.key = score (Y a) 1 y.key)) := by
  let k := fun a => (Y a).length
  have l := score_word (hb.liftFin k) (hX.liftFin k) (read_list hY) (hf.liftFin k)
  have r := score_word (hb.liftFin k) (hY.liftFin k) (read_list hY)
    (Scan.Table.identity (hb.liftFin k))
  apply (bit_forall (q := fun a j =>
    score (X a) (f a) ((Y a).get j).key = score (Y a) 1 ((Y a).get j).key)
    hY.count (Wire.equal_bits l r)).congr
  intro a
  apply congrArg bit
  apply propext
  constructor
  · intro h y hy
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hy
    exact h j
  · exact fun h j => h _ (List.get_mem _ _)

theorem matches_bit (hb : Num Γ b) (hX : ReadList Γ X) (hY : ReadList Γ Y)
    (hf : Scan.Table Γ f) : Num Γ (fun a => bit (Matches (X a) (Y a) (f a))) :=
  (bit_and (scores_equal hb hX hY hf) (scores_equal hb hY hX (hf.inv hb))).congr
    fun _ => congrArg bit (propext (two_sided_test ..).symm)

end GIE.Labels
