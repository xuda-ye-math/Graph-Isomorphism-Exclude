module

public import Isomorphism.First.Enumeration.Mixed.Selection.Points

@[expose] public section

/-!
# Keeping one original point per equal orbit mask
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector

open Formula Image Mixed.Cover GI.Selection GI.Tables GI.Position.Equalizer
open GI.RAM.First.Quartic.LabelScheme GI.Faithful

open GI.RAM.First.Affine.Chart.Letters

theorem representatives_eq {X Y : Type} [DecidableEq Y] (f : X → Y) (l : List X) :
    representatives f l = Last.keep f l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : Last.keep f (x :: l) = Last.row f (x :: l) 0 ++ Last.keep f l := by
      rw [Last.keep,List.ofFn_succ,List.flatten_cons]
      simp only [Last.tail,Last.keep]
    rw [e,representatives,ih,Last.row,List.get_cons_zero]
    by_cases h : f x ∈ l.map f
    · rw [ite_eq_left h,ite_eq_right (mt (Last.head f l x).mp (not_not.mpr h))]
      rfl
    rw [ite_eq_right h,ite_eq_left ((Last.head f l x).mpr h)]
    rfl

variable {α : Type} {Γ : Context α}
    {X Y : α → Type} [∀ i, DecidableEq (Y i)]
    {v : ∀ i, X i → Bits} {l : ∀ i, List (X i)}
    (f : ∀ i, X i → Y i) (h : Archive.Visible Γ v l)
    (he : Num ((Γ.bindFin fun i => (l i).length).bindFin fun z => (l z.1).length)
      (fun z => bit (f z.1.1 ((l z.1.1).get z.1.2) = f z.1.1 ((l z.1.1).get z.2))))

include h he

omit [∀ i, DecidableEq (Y i)] in
theorem fresh : Num (Γ.bindFin fun i => (l i).length)
    (fun z => bit (Last.fresh (f z.1) (l z.1) z.2)) := by
  let n := fun i => (l i).length
  let m := fun z : Σ i, Fin (n i) => n z.1
  have b := (Num.finIndex Γ n).liftFin m
  have c := Num.finIndex (Γ.bindFin n) m
  have t := noneFin (h.count.liftFin n) (p := fun z j =>
      z.2.val < j.val ∧ f z.1 ((l z.1).get z.2) = f z.1 ((l z.1).get j)) (by
    apply (b.iteLt c he (Num.const _ 0)).congr
    intro z
    split
    · rw [and_iff_right ‹_›]
    · exact (bit_false (fun h => ‹¬_› h.1)).symm)
  apply t.congr
  intro z
  simp only [Last.fresh,not_and,ne_eq,Fin.lt_def]

theorem reps : Archive.Visible Γ v (fun i => representatives (f i) (l i)) := by
  let rows := fun i j => if Last.fresh (f i) (l i) j then [v i ((l i).get j)] else []
  apply (Archive.combine rows (Archive.singleton_if h.entries (fresh f h he)) h.count).congr
  intro i
  change (List.finRange (l i).length).flatMap (rows i) =
    (representatives (f i) (l i)).map (v i)
  rw [representatives_eq,Last.keep,List.map_flatten,List.map_ofFn,List.flatMap_def,
    ← List.ofFn_eq_map]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply,Last.row,rows]
  split <;> rfl

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector
