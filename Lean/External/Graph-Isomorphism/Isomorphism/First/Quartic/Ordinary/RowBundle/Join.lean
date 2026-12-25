module

public import Isomorphism.First.Quartic.Ordinary.RowBundle.Data
public import Isomorphism.First.Quartic.Ordinary.RowMarked.Merge
public import Isomorphism.First.Quartic.Ordinary.RowRecover.Grid

@[expose] public section

/-!
# Assembling the matrix of component transporters

For a live row, only candidate images with the requested head are
retained, in their original order. A dummy row admits the full group
at its own index and the empty answer elsewhere. Every result is
shortened in the same faithful numbering.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Linked
open GI.Faithful.Ordinary

variable {α : Type} {Γ : Context α} {d m s k n a l : α → ℕ}
    {G Q : α → Type} [∀ b, Group (G b)] [∀ b, Group (Q b)]
    {t : ∀ b, Linked.Input (d b) (m b) (s b) (k b) (n b) (G b) (Q b)}
    {A : ∀ b, Parts (t b).S.rows (Fin (l b))}

namespace Data

variable {M : ∀ b, Tables.Cells (G b) (k b)}
    (h : Data Γ t) (hr : Regions Γ A) (hw : Word Γ (fun b => matrix (t b) (M b)))
    (i j : ∀ b, Fin (k b)) (hi : Num Γ (fun b => (i b).val)) (hj : Num Γ (fun b => (j b).val))

def candidate (A : ∀ b, Parts (t b).S.rows (Fin (l b))) (M : ∀ b, Tables.Cells (G b) (k b))
    (i j : ∀ b, Fin (k b)) (b : α) (u : Fin (k b)) :=
  if (A b).head u = j b then M b (i b) u else none

include h hr hw hi hj

theorem alternatives :
    Word Γ (fun b => vector (t b).coverNumbered (candidate A M i j b)) := by
  have hu := Num.finIndex Γ k
  have chosen := sameIndex ((hr.liftFin k).head Sigma.snd hu) (hj.liftFin k)
  have cell := ((h.cells hw).liftFin k).cell (fun z => i z.1) Sigma.snd (hi.liftFin k) hu
  apply vector_word (c := fun b => (Payload.cosetCodec (m b)).option)
    (v := fun b u => (candidate A M i j b u).map (GeneratorCoset.project (t b).cover))
    h.rowCount
  apply (Word.iteEq chosen (Num.const _ 1) cell (Word.bit _ false)).congr
  intro z
  simp only [candidate,bit_eq]
  split <;> rfl

theorem assembledAt :
    Word Γ (fun b => QuarticJoined.reply (t b).coverNumbered
      ((t b).assembled (A b) (M b) (i b) (j b))) := by
  let R := fun b => (t b).coverNumbered
  let T := fun b => (t b).targets (A b) (M b) (i b) (j b)
  have stream : Word Γ (fun b => Listed.Merge.stream (R b) (T b)) :=
    (h.alternatives hr hw i j hi hj).congr fun _ => stream_eq _ _
  have merged := (Listed.Merge.raw_word h.degree stream).congr
    (fun b => Listed.Merge.raw_eq (R b) (T b))
  have unit : Scan.Table Γ (fun b => (t b).cover 1) :=
    (Scan.Table.identity h.degree).congr fun _ => congrArg (Codec.permutation _).put (map_one _).symm
  have full := (Word.bit Γ true).append (Word.append h.cover unit)
  have dummy := Word.iteEq (sameIndex hi hj) (Num.const Γ 1) full (Word.bit Γ false)
  have live := sameIndex (hr.head i hi) hi
  apply GI.Quartic.OrdinaryRAM.Regular.Rows.Paired.shorten R
    (fun b => (t b).joined (A b) (M b) (i b) (j b)) h.degree
  apply (Word.iteEq live (Num.const Γ 1) merged dummy).congr
  intro b
  simp only [Linked.Input.joined,bit_eq]
  split
  · rfl
  split <;> rfl

omit hi hj in
theorem assembled :
    Word Γ (fun b => matrix ((t b).bundle (A b)) ((t b).assembled (A b) (M b))) := by
  let v := fun z : Σ b, Fin (k b) => k z.1
  apply matrix_word (t := fun b => (t b).bundle (A b))
    (M := fun b => (t b).assembled (A b) (M b)) h.rowCount
  exact ((h.liftFin k).liftFin v).assembledAt ((hr.liftFin k).liftFin v)
    ((hw.liftFin k).liftFin v) (fun z => z.1.2) Sigma.snd
    ((Num.finIndex Γ k).liftFin v) (Num.finIndex (Γ.bindFin k) v)

end Data
end GI.RAM.Quartic.Focus

