module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Choices

@[expose] public section

/-!
# Generating the bounded candidate and support lists from the slot count
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open Formula Image GI.Position.Equalizer GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.Tables

open GI.RAM.First.Quartic.Terminal

namespace Board

variable (A : Board)

theorem rank_map (I : Finset A.X) (l : List (Fin A.n)) :
    Terminal.rank l (A.image I) = Terminal.rank (l.map A.slot) I := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [Terminal.rank,List.map_cons,List.length_map,ih,A.member]

theorem index (j : Fin A.all.length) :
    (address (A.image (A.all.get j))).val = j.val := by
  have e := congrArg (fun l => l[j.val]?) A.ranks
  have hj : j.val < (List.range (2^A.n)).length := by rw [List.length_range,← A.count_all]; exact j.isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem j.isLt,Option.map_some,
    List.getElem?_eq_getElem hj,List.getElem_range] at e
  change Terminal.rank (List.finRange A.n) (A.image _) = _
  rw [A.rank_map,slot,Ordered.listing]
  exact Option.some.inj e

end Board

variable {α : Type} {Γ : Context α} {A : α → Board} {I : ∀ i, Finset (A i).X}
    {k : α → ℕ}

private theorem singles (l : Bits) : (l.map (fun x => [x])).flatten = l := by
  induction l <;> simp_all

theorem decode (n : Num Γ (fun i => (A i).n)) (u : Num Γ (fun i => 2^(A i).n))
    (h : Num Γ (fun i => (address ((A i).image (I i))).val)) : Shown Γ A I := by
  let q := fun i => (A i).n
  have t := memberWord (Γ := Γ.bindFin q) (m := fun z => q z.1) (Y := fun z => (A z.1).image (I z.1)) (i := fun z => z.2)
    (n.liftFin q) (u.liftFin q) (h.liftFin q) (Num.finIndex Γ q)
  apply (Word.tabulateFin n (f := fun i j => [decide (j ∈ (A i).image (I i))]) t).congr
  intro i
  change (List.ofFn ((fun x => [x]) ∘ fun j => decide (j ∈ (A i).image (I i)))).flatten = _
  rw [← List.map_ofFn,singles]
  rfl

theorem enumerate (n : Num Γ (fun i => (A i).n)) (u : Num Γ (fun i => 2^(A i).n)) :
    Roster Γ A (fun i => (A i).all) := by
  let m := fun i => (A i).all.length
  apply Archive.visible (X := fun i => Finset (A i).X) (f := fun i => (A i).code)
    (l := fun i => (A i).all) (u.congr fun i => (A i).count_all.symm)
  exact decode (Γ := Γ.bindFin m) (A := fun z => A z.1) (I := fun z => (A z.1).all.get z.2)
    (n.liftFin m) (u.liftFin m) ((Num.finIndex Γ m).congr fun z => ((A z.1).index z.2).symm)

theorem choices (n : Num Γ (fun i => (A i).n)) (u : Num Γ (fun i => 2^(A i).n))
    (hk : Num Γ k) : Roster Γ A (fun i => Subset.choices (A i).d.points (k i)) := by
  let m := fun i => (A i).all.length
  have all := enumerate (A := A) n u
  have c := Shown.card (Γ := Γ.bindFin m) (A := fun z => A z.1) (I := fun z => (A z.1).all.get z.2)
    (Archive.Visible.entries all)
  refine Archive.Visible.congr (Archive.Visible.filter all (fun i I => decide (I.card ≤ k i)) ?_)
    (fun i => filter_choices _ (A i).d.distinct _ _ le_rfl)
  apply (c.iteLe (hk.liftFin m) (Num.const _ 1) (Num.const _ 0)).congr
  intro z
  simp only [decide_eq_true_eq,bit]
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

