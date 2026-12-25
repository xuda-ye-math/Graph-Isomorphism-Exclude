module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Filter

@[expose] public section

/-!
# Removing duplicates with the same last-occurrence order
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

open Formula Image Replay

universe u

open GI.RAM.First.Affine.Chart.Letters

variable {α : Type} {Γ : Context α} {X : α → Type} [∀ i, DecidableEq (X i)]
    {f : ∀ i, X i → Bits} {l : ∀ i, List (X i)}

variable (h : Visible Γ f l)
    (he : Num ((Γ.bindFin fun i => (l i).length).bindFin fun z => (l z.1).length)
      (fun z => bit ((l z.1.1).get z.1.2 = (l z.1.1).get z.2)))

include h he

omit [∀ i, DecidableEq (X i)] in
private theorem last :
    Num (Γ.bindFin (fun i => (l i).length))
      (fun z => bit (Last.fresh id (l z.1) z.2)) := by
  let n := fun i => (l i).length
  let m := fun z : Σ i, Fin (n i) => n z.1
  have b := (Num.finIndex Γ n).liftFin m
  have c := Num.finIndex (Γ.bindFin n) m
  have t := noneFin (h.count.liftFin n)
    (p := fun z j => z.2.val < j.val ∧ (l z.1).get z.2 = (l z.1).get j) (by
      apply (b.iteLt c he (Num.const _ 0)).congr
      intro z
      split
      · rw [and_iff_right ‹_›]
      · exact (bit_false (fun h => ‹¬_› h.1)).symm)
  apply t.congr
  intro z
  simp only [Last.fresh,id_eq,not_and,ne_eq,Fin.lt_def]

theorem Visible.dedup : Visible Γ f (fun i => (l i).dedup) := by
  let rows := fun i j => if Last.fresh id (l i) j then [f i ((l i).get j)] else []
  apply (combine rows (singleton_if h.entries (last h he)) h.count).congr
  intro i
  have heq : Last.keep id (l i) = (l i).dedup := by simpa using Last.map id (l i)
  change (List.finRange (l i).length).flatMap (rows i) = (l i).dedup.map (f i)
  rw [← heq,Last.keep,List.map_flatten,List.map_ofFn,List.flatMap_def,← List.ofFn_eq_map]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply,Last.row,rows]
  split <;> rfl
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

