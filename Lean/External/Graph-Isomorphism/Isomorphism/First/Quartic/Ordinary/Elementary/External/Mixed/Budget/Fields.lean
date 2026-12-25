module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Budget.Interface

@[expose] public section

/-!
# Encoding and reading rows and jobs in the batch numbering
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover


open Replay

namespace Budget

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}


theorem split {v w : α → Bits} (h : Word Γ (fun i => wrap (v i) ++ w i)) :
    Word Γ v ∧ Word Γ w :=
  ⟨(leading h).congr (fun _ => part_wrap ..),(suffix h).congr (fun _ => rest_wrap ..)⟩

variable {r s : ∀ i, (b i).rowType} {q : ∀ i, (b i).taskType}

theorem pack (p : Shown Γ (fun i => (b i).panel) (fun i => (r i).1))
    (u : Shown Γ (fun i => (b i).panel) (fun i => (r i).2.1))
    (v : Shown Γ (fun i => (b i).panel) (fun i => (r i).2.2)) :
    Word Γ (fun i => (b i).rowWord (r i)) :=
  ((wrapping p).append (wrapping u)).append v

theorem unpack (h : Word Γ (fun i => (b i).rowWord (r i))) :
    Shown Γ (fun i => (b i).panel) (fun i => (r i).1) ∧
    Shown Γ (fun i => (b i).panel) (fun i => (r i).2.1) ∧
    Shown Γ (fun i => (b i).panel) (fun i => (r i).2.2) := by
  have w := h.congr fun i => List.append_assoc (wrap ((b i).panel.code (r i).1))
    (wrap ((b i).panel.code (r i).2.1)) ((b i).panel.code (r i).2.2)
  exact ⟨(split w).1,split (split w).2⟩

theorem equal (h : Word Γ (fun i => (b i).rowWord (r i)))
    (k : Word Γ (fun i => (b i).rowWord (s i))) :
    Num Γ (fun i => bit (r i = s i)) := by
  obtain ⟨a,c,d⟩ := unpack h
  obtain ⟨p,u,v⟩ := unpack k
  apply (bit_and (Shown.equal a p) (bit_and (Shown.equal c u) (Shown.equal d v))).congr
  intro i
  exact congrArg bit (propext (by
    rw [Prod.ext_iff (x := r i),Prod.ext_iff (x := (r i).2)]
    rfl))

theorem task (r : Word Γ (fun i => (b i).rowWord (q i).1))
    (g : Scan.Table Γ (fun i => (b i).perm (q i).2)) :
    Word Γ (fun i => (b i).taskWord (q i)) := (wrapping r).append g

theorem read (h : Word Γ (fun i => (b i).taskWord (q i))) :
    Word Γ (fun i => (b i).rowWord (q i).1) ∧ Scan.Table Γ (fun i => (b i).perm (q i).2) :=
  split h

end Budget

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

