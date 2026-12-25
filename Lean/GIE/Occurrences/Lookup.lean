module

public import GIE.Occurrences.Split
public import GIE.Arrays.Index
public import GIE.Closure.Update

@[expose] public section

/-! # The table for the canonical lift is obtained by scanning the two partitions -/

noncomputable section
namespace GIE.Occurrences

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GIE.Arrays GIE.Machine GIE.Closure Equiv

variable {X : α → Type} {f g : ∀ i, Fin (n i) → X i}

def relation {v : ℕ} {A : Type} (f : Fin v → A) : Relation (Fin v) := fun i j => f i = f j

theorem rank_num {j : ∀ i, Fin (n i)} (hn : Num Γ n)
    (h : Board Γ (fun i => relation (f i))) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => rank (f i) (j i)) := by
  apply Truth.count hn (F := fun i x => f i x = f i (j i) ∧ x < j i)
  have k := Num.finIndex Γ n
  have r := hj.liftFin n
  exact ((h.lift n).get (x := Sigma.snd) (y := fun z => j z.1) k r).both
    (Truth.less k r)

theorem lift_word {e : ∀ i, Perm (X i)} (h : ∀ i, Same (f i) (g i) (e i))
    (hn : Num Γ n) (hf : Board Γ (fun i => relation (f i)))
    (hg : Board Γ (fun i => relation (g i)))
    (b : Board Γ (fun i x y => f i x = e i (g i y))) :
    Scan.Table Γ (fun i => (h i).lift) := by
  let p (z : Pos n) (x : Fin (n z.1)) :=
    f z.1 x = e z.1 (g z.1 z.2) ∧ rank (f z.1) x = rank (g z.1) z.2
  have q : ∀ z, ∃ x, p z x := fun z => (h z.1).select z.2
  have s := (hn.liftFin n).liftFin (next n)
  have f' := rank_num (Γ := Context2 Γ n) (f := fun z => f z.1.1) (n := next (next n)) (j := Sigma.snd) s ((hf.lift n).lift (next n)) (iy Γ n)
  have g' := rank_num (Γ := Context2 Γ n) (f := fun z => g z.1.1) (n := next (next n)) (j := fun z : Pos (next n) => z.1.2) s
    ((hg.lift n).lift (next n)) (ix Γ n)
  have c := ((b.lift n).lift (next n)).get (x := Sigma.snd) (y := fun z => z.1.2)
    (iy Γ n) (ix Γ n)
  apply Scan.table hn
  apply (first_num (Q := p) q (hn.liftFin n) (c.both (Truth.num f' g'))).congr
  intro z
  have r := first_hit (q z)
  exact congrArg Fin.val (unique (f := f z.1)
    (r.1.trans ((h z.1).value z.2).symm) (r.2.trans ((h z.1).position z.2).symm))

theorem colors_num (hn : Num Γ n) (ht : Num Γ m) (h : Board Γ (fun i => relation (f i))) :
    Num (Γ.bindFin n) (fun z => color (f z.1) (m z.1) z.2) := by
  let x := fun z : Pos (next n) => z.1.2
  let y := fun z : Pos (next n) => z.2
  have p := (h.lift n).lift (next n)
  have size := size_board (x := x) p (ix Γ n)
  have large := Truth.less ((ht.liftFin n).liftFin (next n)) size
  have eq := Truth.same (x := x) (y := y) (ix Γ n) (iy Γ n)
  have a := p.get (x := x) (y := y) (ix Γ n) (iy Γ n)
  apply first_num (fun z : Pos n => inhabited (f z.1) (m z.1) z.2) (hn.liftFin n)
  apply (a.both (large.neg.either eq)).iff
  intro z
  rw [twin_iff]
  have u (i : α) (j : Fin (n i)) : amount (relation (f i) j) = multi (f i) (f i j) :=
    congrArg amount (funext fun _ => propext eq_comm)
  rw [u,not_lt]
  rfl

end GIE.Occurrences
