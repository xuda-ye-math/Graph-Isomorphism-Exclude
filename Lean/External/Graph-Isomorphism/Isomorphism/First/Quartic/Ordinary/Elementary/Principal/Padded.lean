module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Framed
public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Square

@[expose] public section

/-!
# Sparse batches as full matrices with silent empty entries
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


open Layers

namespace Padded

variable {I : Type} [DecidableEq I] {G : Type}

theorem pick_erase (r : I → Sparse.Cell G) (b : I) (hb : r b = none) (l : List I) :
    Sparse.pick r (l.erase b) = Sparse.pick r l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i = b
    · subst i
      rw [List.erase_cons_head,Sparse.pick,hb]
    rw [List.erase_cons_tail (by simpa using h),Sparse.pick,Sparse.pick]
    cases r i
    · exact ih
    · rfl

theorem outside (f : ∀ z : I × I, Sparse.Reply G z) (l : List (I × I))
    {i j : I} (h : (i,j) ∉ l) : (Sparse.batch G l).run f i j = none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨he,hn⟩ := not_or.mp (mt List.mem_cons.mpr h)
    rw [Sparse.batch,Query.run,Query.run_bind,Query.run,ite_eq_right he]
    exact ih hn

theorem erase_log (l : List I) (hl : l.Nodup) (b : I) (f : I → Script) :
    l.flatMap (fun i => if i = b then [] else f i) = (l.erase b).flatMap f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons]
    by_cases he : i = b
    · subst i
      rw [List.erase_cons_head,ite_eq_left rfl,List.nil_append,ih hn,
        List.erase_of_not_mem hi]
    rw [List.erase_cons_tail (by simpa using he),List.flatMap_cons,
      ite_eq_right he,ih hn]

variable (l : List I) (a b : I)

def frame {Y : Type} (z : Y) (t : I → I → Y) (i j : I) :=
  if i = a then z else if j = b then z else t i j

theorem erased (f : I → I → Script) (hn : l.Nodup) :
    l.flatMap (fun i => l.flatMap (frame a b [] f i)) =
      (Sparse.rest l a b).flatMap (fun z => f z.1 z.2) := by
  rw [Sparse.rest,← Layers.Batch.row_order _ _ f,← erase_log l hn a]
  apply congrArg (List.flatMap · l)
  funext i
  by_cases hi : i = a
  · simp [frame,hi]
  rw [ite_eq_right hi,← erase_log l hn b (f i)]
  apply congrArg (List.flatMap · l)
  funext j
  exact ite_eq_right hi

theorem batch (f : I → I → Sparse.Cell G) (hn : l.Nodup) (hf : ∀ i, i ∈ l) :
    (Sparse.batch G (Sparse.rest l a b)).run (fun p => f p.1 p.2) =
      frame a b none f := by
  funext i j
  unfold frame
  by_cases hi : i = a
  · rw [ite_eq_left hi]
    apply outside
    intro h
    exact (hn.mem_erase_iff.mp (List.mem_product.mp h).1).1 hi
  rw [ite_eq_right hi]
  by_cases hj : j = b
  · rw [ite_eq_left hj]
    apply outside
    intro h
    exact (hn.mem_erase_iff.mp (List.mem_product.mp h).2).1 hj
  rw [ite_eq_right hj]
  exact Sparse.batch_get _ _ _ _ (Sparse.rest_mem l a hf b i j hi hj)

end Padded

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
