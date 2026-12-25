module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Scene
public import Isomorphism.First.Caller.Image.Result
public import Isomorphism.First.Caller.Factor.Abelian

@[expose] public section

/-!
# Numbering the stabilizer task and computing its first normal factor

The adjustment is reversible on the input matrix by compatibility.
The inverse transformation of a returned coset does not require a
validity hypothesis. The normal-factor search receives its exact
threshold in unary, derived from the original numbered input length.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Tables GI.Tables.Fixed
open GI.Graph.FirstPlans.Frame.Layers (adjust adjustInput adjustOutput backInput backOutput
  packet imageRoutine imageData finderRoutine finderInput firstData abelianInput abelianBit
  abelian_test)

variable {α : Type} {Γ : Context α} {r : Rates} {a : ℕ} {z : α → Scene r a}

theorem localWord {u v : α → Bits} (P : ℕ → Program) (A : ℕ → ℕ) (b : ℕ)
    (run : ∀ k i s, low s → high k s →
      RunsTo (P k) (s.set 0 (u i)) (s.set 0 (v i)) (A k * ((u i).length+2)^b))
    (input : Word Γ u) : Word Γ v := by
  let fee := fun k t => A k * (t+2)^b
  have poly (k : ℕ) : Poly (fee k) :=
    (Poly.const (A k)).mul (Align.poly_pow (Poly.input.add (Poly.const 2)) b)
  exact Align.service P fee poly
    (fun k i _ le s lo hi => (run k i s lo hi).mono
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right le _) _))) input

namespace Visible

variable (v : Visible Γ z)

include v

theorem adjusted : Word Γ (fun i => (z i).adjusted) :=
  localWord adjust.forward adjust.A adjust.b
    (fun k i => adjust.forward_run k (z i).y (z i).valid) v.raw

theorem restore (y : ∀ i, Answer (z i).carrier)
    (word : Word Γ (fun i => ShortRead.Pullback.reply (z i).base.action (y i))) :
    Word Γ (fun i => backOutput (z i).y (y i)) :=
  localWord adjust.back adjust.A adjust.b
    (fun k i => adjust.back_run k (z i).y (y i)) (v.raw.append word)

theorem image : Word Γ (fun i => imageData (z i).image) :=
  localWord imageRoutine.program (fun _ => imageRoutine.A) imageRoutine.b
    (fun k i => imageRoutine.run k (z i).task (z i).grid) v.adjusted

theorem threshold : Num Γ (fun i => SplitWork.threshold (z i).image) :=
  v.toHeader.limit (fun i => (z i).hd) 13

theorem first : Word Γ (fun i => firstData (z i).factor) := by
  let input := fun i => finderInput (z i).image
  have data : Word Γ input := v.threshold.put.append v.image
  apply localWord finderRoutine.program finderRoutine.A finderRoutine.b _ data
  intro k i u lo hi
  apply (finderRoutine.run k r (z i).hd (z i).aut (z i).image u lo hi).mono
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [input,finderInput,List.length_append,Codec.nat_length]
  omega

theorem rows : Num Γ (fun i => (z i).degree) :=
  v.first.headField.congr (fun _ => field_zero _ _)

theorem size : Num Γ (fun i => (z i).s) :=
  (read (x := fun i => (z i).x) v.input).1.degree

theorem gens : PermList Γ (fun i => (z i).factor.gens.map (z i).image.P.subtype) :=
  (v.first.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)

theorem test : Num Γ (fun i => bit (IsMulCommutative (z i).factor.U)) := by
  have h := Atom.Grow.isTrivial (v.gens.commutators v.gens v.rows) v.rows
  apply h.congr
  intro i
  let _ := (z i).factor.decideAbelian
  have eq : (abelianInput (z i).factor).abelian = true ↔ IsMulCommutative (z i).factor.U := by
    rw [abelian_test,abelianBit,decide_eq_true_eq]
  exact congrArg bit (propext eq)

end Visible
end GI.Quartic.TableRAM.Primitive

