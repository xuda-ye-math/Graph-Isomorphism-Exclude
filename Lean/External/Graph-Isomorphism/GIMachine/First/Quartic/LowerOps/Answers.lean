module

public import GIMachine.First.Quartic.LowerOps.Data
public import GIMachine.First.Adjusted.Shift
public import GIMachine.First.Listed.Merge.Result

@[expose] public section

/-!
# Faithful answers on each child and on each parent

Shifting an answer, merging the successful answers, and recompressing
their union use only their visible columns. The stream includes each
failure bit and keeps the order of every occurrence.
-/

namespace GI.RAM.First.Quartic.LowerOps

open Formula GI.Tables GI.Faithful
open Affine.Transversal (Job)

variable {α : Type} {Γ : Context α} {z : α → Job}
    {u : ∀ i, (z i).H} {c : ∀ i, Answer (z i).H}

theorem answer_shift (x : Job) (g : x.H) (a : Answer x.H) :
    Adjusted.shift false x.s ((Codec.permutation x.s).put (x.v g)) (answer x a) =
    answer x (Fixed.shift g a) := by
  have h := Adjusted.shift_eq (x.v g) false (a.map (GeneratorCoset.project x.v))
  refine h.trans ?_
  cases a with
  | none => rfl
  | some a =>
    change Meet.tag (some ⟨a.generators.map x.v, x.v a.rep * x.v g⟩) =
      Meet.tag (some ⟨a.generators.map x.v, x.v (a.rep * g)⟩)
    rw [map_mul]

theorem shifted (size : Num Γ (fun i => (z i).s))
    (hu : Scan.Table Γ (fun i => (z i).v (u i)))
    (hc : Word Γ (fun i => answer (z i) (c i))) :
    Word Γ (fun i => answer (z i) (Fixed.shift (u i) (c i))) :=
  (Adjusted.shift_word false size hu hc).congr fun i => answer_shift (z i) (u i) (c i)

theorem compact (size : Num Γ (fun i => (z i).s))
    (hc : Word Γ (fun i => answer (z i) (c i))) :
    Word Γ (fun i => answer (z i) (shrink (z i).S.base (c i))) := by
  apply (Restrict.compact_word size (r := fun i =>
    (c i).map (GeneratorCoset.project (z i).v)) hc).congr
  intro i
  rw [Restrict.compactBits, show (z i).v = (z i).S.base.action from rfl,
    Restrict.compact_project]
  rfl

theorem merge (size : Num Γ (fun i => (z i).s))
    {l : ∀ i, List (Answer (z i).H)}
    (hl : Word Γ (fun i => answers (z i) (l i))) :
    Word Γ (fun i => answer (z i)
      (shrink (z i).S.base (GeneratorCoset.merge (l i)))) :=
  compact (z := z) (c := fun i => GeneratorCoset.merge (l i)) size
    ((Listed.Merge.raw_word size hl).congr fun i => Listed.Merge.raw_eq (z i).S.base (l i))

namespace Data

variable (h : Data Γ z)
include h

theorem shift (hu : Scan.Table Γ (fun i => (z i).v (u i)))
    (hc : Word Γ (fun i => answer (z i) (c i))) :
    Word Γ (fun i => answer (z i) (Fixed.shift (u i) (c i))) :=
  shifted (z := z) (c := c) (u := u) h.size hu hc

theorem gather {l : ∀ i, List (Answer (z i).H)}
    (hl : Word Γ (fun i => answers (z i) (l i))) :
    Word Γ (fun i => answer (z i)
      (shrink (z i).S.base (GeneratorCoset.merge (l i)))) :=
  merge (z := z) (l := l) h.size hl

theorem target {j : ∀ i, (z i).L.Index}
    (hu : Scan.Table Γ (fun i => (z i).v (u i)))
    (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => (z i).v (Fixed.OrbitLayer.target (z i).L (u i) (j i))) := by
  have rep := (Affine.Transversal.entry h.toData h.lifts (i := j) hj).left
  apply Word.congr (Scan.Table.mul rep hu h.size)
  intro i
  exact congrArg (Codec.permutation (z i).s).put
    (map_mul (z i).v ((z i).L.atIndex (j i)) (u i)).symm

end Data

end GI.RAM.First.Quartic.LowerOps
