module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Budget.Fields
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images

@[expose] public section

/-!
# Enumerating the exact three-set row list

The domain is the supplied batch in its listed order. We enumerate all
three mask ranges in that order, filter the first one for nonemptiness,
then take the two Cartesian products in the order of the semantic list.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Budget

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.Position GI.Position.BudgetTest

open Replay (wrap wrapping)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

private theorem pairs {X Y : α → Type} {xs : ∀ i, List (X i)} {ys : ∀ i, List (Y i)}
    {u : ∀ i, X i → Bits} {v : ∀ i, Y i → Bits}
    (p : Archive.Visible Γ u xs) (q : Archive.Visible Γ v ys) :
    Archive.Visible Γ (fun i z => wrap (u i z.1) ++ v i z.2) (fun i => xs i ×ˢ ys i) := by
  let n := fun i => (xs i).length
  let m := fun z : Σ i, Fin (n i) => (ys z.1).length
  let f := fun i (z : X i × Y i) => wrap (u i z.1) ++ v i z.2
  have a := (Archive.Visible.entries p).liftFin m
  have c := Archive.Visible.entries (Archive.Visible.liftFin q n)
  have data := Archive.product (f := f) xs ys (fun _ => id)
    (Archive.Visible.count p) (Archive.Visible.count q) ((wrapping a).append c)
  exact Archive.Visible.congr data (fun _ => List.map_id _)

private theorem active {A : α → Board} {xs : ∀ i, List (Finset (A i).X)}
    (h : Roster Γ A xs) :
    Roster Γ A (fun i => (xs i).filter fun I => decide I.Nonempty) := by
  let n := fun i => (xs i).length
  have c := Shown.card (Γ := Γ.bindFin n) (A := A ∘ Sigma.fst)
    (I := fun z => (xs z.1).get z.2) (Archive.Visible.entries h)
  refine Archive.Visible.filter h _ ?_
  apply ((Num.const _ 0).iteLt c (Num.const _ 1) (Num.const _ 0)).congr
  intro z
  simp only [decide_eq_true_eq,bit,Finset.card_pos]

theorem size (h : Surface Γ b) : Num Γ (fun i => (b i).panel.n) :=
  (Shown.card h.shown).congr fun _ => (Fintype.card_coe _).symm

theorem count (h : Surface Γ b) : Num Γ (fun i => (b i).listed.length) :=
  (size h).congr fun i => (Equalizer.Ordered.length (b i).panel.d).symm

theorem masks (h : Surface Γ b) : Num Γ (fun i => 2^(b i).panel.n) :=
  Principal.Grade.power (Num.const _ 2) (size h) h.visible.display.power
    (fun _ => by decide) fun i => Nat.pow_le_pow_right (by decide)
      ((Fintype.card_coe _).le.trans (Finset.card_le_univ _))

theorem quota (h : Surface Γ b) : Num Γ (fun i => Splitting.budget (b i).listed.length) :=
  let n := (GI.RAM.Quartic.Binary.log (GI.RAM.Quartic.Binary.ofNum (count h))).add (Num.const _ 1)
  ((Num.const _ Splitting.coefficient).mul (Cap.fixed_power n 3)).add (Num.const _ 1)

theorem rowList (h : Surface Γ b) :
    Archive.Visible Γ (fun i => (b i).rowWord) (fun i => (b i).rowList) := by
  let A := fun i => (b i).panel
  have lists := fun {k : α → ℕ} (hk : Num Γ k) => choices (A := A) (size h) (masks h) hk
  have first := active (A := A) (lists h.visible.display.parameter)
  have rest := pairs (lists (Num.const _ 1)) (lists (quota h))
  have all := pairs first rest
  refine Archive.Records.congr all ?_
  intro i
  apply List.map_congr_left
  intro r _
  exact (List.append_assoc _ _ _).symm

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Budget
