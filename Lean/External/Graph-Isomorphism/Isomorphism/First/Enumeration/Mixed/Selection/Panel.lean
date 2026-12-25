module

public import Isomorphism.First.Enumeration.Mixed.Selection.Input

@[expose] public section

/-!
# Enumerating admissible unions in a displayed parent
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector

open Formula Image Mixed.Cover GI.Selection GI.Tables GI.Position.Equalizer
open GI.RAM.First.Quartic.LabelScheme GI.Faithful

namespace Panel

variable {α : Type} {Γ : Context α} {u : α → World} {v : ∀ i, Site (u i).ρ}
    (h : Panel Γ v) (d : Input Γ u)
    {J : ∀ i, Finset (Fin (v i).arity)}
    (m : Shown Γ (fun i => numbers (v i).arity) J)

include h d m

theorem portion : Shown Γ (fun i => (u i).B) (fun i => (v i).portion (u i).E (J i)) := by
  let n := fun i => (u i).B.n
  let l := fun z : Σ i, Fin (n i) => (v z.1).arity
  have p := h.liftFin n
  apply Shown.make d.degree
  have inside := Shown.atSlot (d.liftFin n).active Sigma.snd (Num.finIndex Γ n)
  have chosen := mem_number (Γ := (Γ.bindFin n).bindFin l) (n := fun z => l z.1)
    (J := fun z => J z.1.1) ((m.liftFin n).liftFin l) Sigma.snd
    (Num.finIndex (Γ.bindFin n) l)
  have point := Shown.atSlot p.table.all (fun z => z.1.2) ((Num.finIndex Γ n).liftFin l)
  have some := bit_exists (Γ := Γ.bindFin n) (n := l) (q := fun z j => j ∈ J z.1 ∧
    (u z.1).B.slot z.2 ∈ (v z.1).children j) p.count (bit_and chosen point)
  exact (bit_and inside some).congr fun z => congrArg bit
    (propext ((v z.1).mem_portion _ _ _).symm)

theorem passes : Num Γ (fun i => bit (decide ((v i).good (u i).E (u i).b (J i)) = true)) := by
  have c := Shown.card (h.portion d m)
  have b := leBit (Shown.card m) d.goal
  have lo := leBit d.goal c
  have hi := leBit c ((Num.const Γ 2).mul d.goal)
  exact (bit_and b (bit_and lo hi)).congr fun _ => congrArg bit decide_eq_true_eq.symm

omit m in
theorem candidates : Cover.Roster Γ (fun i => (u i).B) (fun i => (u i).scan (v i)) := by
  let rows := fun i => Subset.choices (List.finRange (v i).arity) (u i).b
  let accept := fun i s => decide ((v i).good (u i).E (u i).b s)
  let valid := fun i => (rows i).filter (accept i)
  let n := fun i => (rows i).length
  let l := fun i => (valid i).length
  have a := indexed h.count (d.subsets h.count h.bounded) d.goal
  have b := Archive.Visible.filter a accept
    ((h.liftFin n).passes (d.liftFin n) (J := fun z => (rows z.1).get z.2)
      (Archive.Visible.entries a))
  apply Archive.map valid (fun i => (v i).portion (u i).E) (Archive.Visible.count b)
  exact (h.liftFin l).portion (d.liftFin l) (J := fun z => (valid z.1).get z.2)
    (Archive.Visible.entries b)

end Panel

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector
