module

public import GIE.Anchors.Answer
public import GIE.Machine.Arrays
public import GIMachine.Quartic.Affine.Advance.Arithmetic

@[expose] public section

/-! # Extracting tuple digits and writing their individual colours -/

noncomputable section
namespace GIE.Anchors

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GIE.Wire

variable {α : Type} {Γ : Context α} {n k t : α → ℕ}
  {a : ∀ i, Code (n i) (k i)} {j : ∀ i, Fin (k i)} {x : ∀ i, Fin (n i)}

theorem read_digit (hn : Num Γ n) (hw : Num Γ (fun i => span (n i) (k i)))
    (ha : Num Γ (fun i => (a i).val)) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (digit (a i) (j i)).val) := by
  have b := hn.add (.const _ 1)
  have p := Affine.Principal.Grade.power b hj hw (fun _ => Nat.succ_pos _)
    (fun i => Nat.pow_le_pow_right (Nat.succ_pos (n i)) (j i).isLt.le)
  exact Radix.mod (Atom.Prime.divide ha p) b

theorem read_hits (hn : Num Γ n) (hw : Num Γ (fun i => span (n i) (k i)))
    (ha : Num Γ (fun i => (a i).val)) (hx : Num Γ (fun i => (x i).val)) :
    Truth (Γ.bindFin k) (fun z => digit (a z.1) z.2 = (x z.1).succ) :=
  Truth.same (Γ := Γ.bindFin k) (n := fun z => n z.1 + 1) (x := fun z => digit (a z.1) z.2)
    (y := fun z => (x z.1).succ)
    (read_digit (Γ := Γ.bindFin k) (n := fun z => n z.1) (k := next k) (a := fun z => a z.1) (j := Sigma.snd) (hn.liftFin k)
      (hw.liftFin k) (ha.liftFin k) (Num.finIndex Γ k))
    ((hx.liftFin k).add (.const _ 1))

theorem support_mask (hn : Num Γ n) (hk : Num Γ k)
    (hw : Num Γ (fun i => span (n i) (k i))) (ha : Num Γ (fun i => (a i).val)) :
    Mask Γ (fun i => support (a i)) := by
  apply Mask.make hn
  apply Truth.any (hk.liftFin n) (F := fun z j => digit (a z.1) j = z.2.succ)
  exact read_hits (Γ := Γ.bindFin n) (n := next n) (k := fun z => k z.1) (a := fun z => a z.1) (x := Sigma.snd) (hn.liftFin n)
    (hw.liftFin n) (ha.liftFin n) (Num.finIndex Γ n)

theorem read_ink (hn : Num Γ n) (hk : Num Γ k) (hw : Num Γ (fun i => span (n i) (k i)))
    (ha : Num Γ (fun i => (a i).val)) (hx : Num Γ (fun i => (x i).val)) :
    Word Γ (fun i => ink (a i) (x i)) := by
  have e := read_hits (a := a) (x := x) hn hw ha hx
  apply (Word.tabulateFin hk (f := fun i j => [decide (digit (a i) j = (x i).succ)])
    (Machine.flag (Γ := Γ.bindFin k) (P := fun z => digit (a z.1) z.2 = (x z.1).succ) e)).congr
  intro i
  simp [ink,List.ofFn_eq_map,← List.flatMap_def]
  induction List.finRange (k i) with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem paint_visible {G : ∀ i, SimpleGraph (Fin (n i))}
    (hn : Num Γ n) (hk : Num Γ k) (hw : Num Γ (fun i => span (n i) (k i)))
    (hg : Board Γ (fun i => (G i).Adj)) (ha : Num Γ (fun i => (a i).val)) :
    Lift.Scene.Visible Γ (fun i => paint (G i) (a i)) := by
  refine ⟨View.make hn ?_,View.make hn (Word.const _ (binary False)),hg⟩
  exact read_ink (Γ := Γ.bindFin n) (n := next n) (k := fun z => k z.1) (a := fun z => a z.1) (x := Sigma.snd) (hn.liftFin n)
    (hk.liftFin n) (hw.liftFin n) (ha.liftFin n) (Num.finIndex Γ n)

theorem unit_word (t : α → ℕ) (hn : Num Γ n) :
    Word Γ (fun i => Candidate.word (some (unitSeed (n i) (t i)))) :=
  Candidate.write (z := fun i => (unitSeed (n i) (t i)).z)
    ⟨Word.const _ (Codec.nat.put 0),Scan.Table.identity hn⟩

end GIE.Anchors
