module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Input
public import Isomorphism.First.Quartic.Ordinary.RowMarked.Expanded
public import Isomorphism.First.Quartic.Ordinary.RowBall.Parts

@[expose] public section

/-!
# Expanding paired inputs to their diagonal grid

The two point columns act on the two factors of the grid. A grid
point belongs to a row precisely when both coordinates belong to
that row. Its colors compare the coordinates before and after the
two given permutations.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image GI.Faithful GI.Faithful.Linked

variable {α β : Type} {Γ : Context α} {d m s k n : α → ℕ}
    {G Q : α → Type} [∀ i, Group (G i)] [∀ i, Group (Q i)]
    {x : ∀ i, Linked.Paired (d i) (m i) (s i) (k i) (n i) (G i) (Q i)}


namespace PairData

variable (h : PairData Γ x)
include h


theorem incidenceAt (j : ∀ i, Fin (k i)) (z : ∀ i, Fin (n i))
    (hj : Num Γ (fun i => (j i).val)) (hz : Num Γ (fun i => (z i).val)) :
    Num Γ (fun i => bit ((x i).incidence (j i) (z i) = true)) := by
  let f := fun i (a : Fin (k i*n i)) =>
    (x i).incidence (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
  have hw : Word Γ (fun i => List.ofFn (f i)) := h.incidence.congr fun _ => flat _
  apply (letter hw (fun i => finProdFinEquiv (j i,z i)) (hz.add (h.pointCount.mul hj))).congr
  intro i
  simp only [f,Equiv.symm_apply_apply]

theorem grid : PermList Γ (fun i => (x i).generators.map (x i).B.grid.toPerm) := by
  let l := fun i => (x i).generators
  let t := fun i => (l i).length
  let g := fun z : Σ i, Fin (t i) => (l z.1).get z.2
  apply Atom.Probe.mapTables (l := l) (fun i => (x i).B.grid.toPerm)
    (h.cover.count.congr fun _ => List.length_map _)
  exact productTable (fun z => ((x z.1).B.side 0).toPerm (g z))
    (fun z => ((x z.1).B.side 1).toPerm (g z))
    (h.pointCount.liftFin t) (h.pointCount.liftFin t)
    (Atom.Probe.entries (l := l) (f := fun i => ((x i).B.side 0).toPerm) (h.side 0) h.pointCount)
    (Atom.Probe.entries (l := l) (f := fun i => ((x i).B.side 1).toPerm) (h.side 1) h.pointCount)
    (fun _ _ => rfl)

theorem diagonal {u v : ∀ i, Perm (n i)} (hu : Scan.Table Γ u) (hv : Scan.Table Γ v) :
    Data Γ (fun i => (x i).diagonal (u i) (v i)) := by
  let l := fun i => n i * n i
  let a := fun z : Σ i, Fin (l i) => (finProdFinEquiv.symm z.2).1
  let b := fun z : Σ i, Fin (l i) => (finProdFinEquiv.symm z.2).2
  have ha : Num (Γ.bindFin l) (fun z => (a z).val) :=
    first (k := fun z => n z.1) (w := Sigma.snd) (h.pointCount.liftFin l) (Num.finIndex Γ l)
  have hb : Num (Γ.bindFin l) (fun z => (b z).val) :=
    second (k := fun z => n z.1) (w := Sigma.snd) (h.pointCount.liftFin l) (Num.finIndex Γ l)
  have ht := h.pointCount.mul h.pointCount
  refine ⟨h.parameter,h.degree,h.topDegree,h.rowCount,ht,h.cover,h.top,h.numbered,h.rows,
    h.grid,?_,?_,?_⟩
  · apply letters (f := fun i => Twin.mark (n i)) ht
    apply (sameIndex (i := a) (j := b) ha hb).congr
    intro z
    exact congrArg bit decide_eq_true_eq.symm
  · apply letters (f := fun i => Twin.shifted (u i) (v i)) ht
    apply (sameIndex (i := fun z => u z.1 (a z)) (j := fun z => v z.1 (b z))
      ((hu.liftFin l).apply ha) ((hv.liftFin l).apply hb)).congr
    intro z
    exact congrArg bit decide_eq_true_eq.symm
  let t := fun z : Σ i, Fin (k i) => l z.1
  have hi := (Num.finIndex Γ k).liftFin t
  have hm := (h.pointCount.liftFin k).liftFin t
  have hw := Num.finIndex (Γ.bindFin k) t
  let w := (h.liftFin k).liftFin t
  apply square (f := fun i => ((x i).diagonal (u i) (v i)).incidence) h.rowCount ht
  apply (bit_and
    (w.incidenceAt (fun z => z.1.2) (fun z => (finProdFinEquiv.symm z.2).1) hi
      (first (k := fun z => n z.1.1) (w := Sigma.snd) hm hw))
    (w.incidenceAt (fun z => z.1.2) (fun z => (finProdFinEquiv.symm z.2).2) hi
      (second (k := fun z => n z.1.1) (w := Sigma.snd) hm hw))).congr
  intro z
  exact congrArg bit (Bool.and_eq_true _ _).symm

end PairData
end GI.RAM.Quartic.Focus

