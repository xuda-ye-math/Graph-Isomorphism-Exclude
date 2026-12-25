module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Letters
public import Isomorphism.First.Quartic.Ordinary.RowControl.Actions
public import GIMachine.Quartic.Affine.Advance.Sum

@[expose] public section

/-!
# Evaluating the two moving actions

Read a stabilizer generator through the original faithful cover, apply
one side to the decoded letter, and count its predecessors in the same
row. The row stabilizer preserves that alphabet on both sides.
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

theorem sideAction (r : Fin 2) : Column Γ (fun i => (x i).sides.coverNumbered)
    (fun i => ((x i).B.side r).toPerm) :=
  ⟨h.degree,h.pointCount,h.cover,h.side r⟩

variable (j : ∀ i, Fin (k i)) (hj : Num Γ (fun i => (j i).val))
include hj

theorem movingSide (r : Fin 2) (g : ∀ i, (x i).B.square.isotropy (j i))
    (hg : Scan.Table Γ (fun i => (x i).cover (g i).val)) :
    Scan.Table Γ (fun i => (x i).movingSide (j i) r (g i)) := by
  have hs := (h.sideAction r).element (fun i => (g i).val) hg
  let l := fun i => ((x i).letters (j i)).card
  let b := fun z : Σ i, Fin (l i) => ((x z.1).alphabet (j z.1)).symm z.2
  have hb := (h.liftFin l).decodeLetter (fun z => j z.1) (hj.liftFin l) Sigma.snd
    (Num.finIndex Γ l)
  have ha := (hs.liftFin l).apply (j := fun z => (b z).val) hb
  apply Scan.table (h.letterCount j hj)
  apply ((h.liftFin l).letterRank (fun z => j z.1) (hj.liftFin l) ha).congr
  intro z
  exact LetterRank.position _ (((x z.1).letterAction (j z.1) r).toPerm (g z.1) (b z))

theorem movingList (l : ∀ i, List ((x i).B.square.isotropy (j i)))
    (hl : PermList Γ (fun i => (l i).map fun g => (x i).cover g.val)) :
    PermList Γ (fun i => (l i).map ((x i).movingPair (j i))) := by
  have ha (r : Fin 2) :
      PermList Γ (fun i => (l i).map ((x i).movingSide (j i) r)) := by
    let a := fun i => (l i).length
    apply Atom.Probe.mapTables (l := l) (fun i => (x i).movingSide (j i) r)
      (hl.count.congr fun _ => List.length_map _)
    exact (h.liftFin a).movingSide (fun z => j z.1) (hj.liftFin a) r
      (fun z => (l z.1).get z.2) (Atom.Probe.entries (l := l)
        (f := fun i g => (x i).cover g.val) hl h.degree)
  have hc := h.letterCount j hj
  exact First.Quartic.Inflation.Affine.Principal.SumRows.join l
    (fun i => (x i).movingSide (j i) 0) (fun i => (x i).movingSide (j i) 1)
    hc hc (ha 0) (ha 1)

omit hj in
theorem control {a : α → ℕ} {u v : ∀ i, Perm (n i)}
    (hu : Scan.Table Γ u) (hv : Scan.Table Γ v) (hg : ∀ i, GammaHat (d i) (G i))
    (ha : ∀ i j, Nat.card ((x i).B.fiber j) ≤ a i) :
    Control Γ (fun i => (x i).diagonal (u i) (v i))
      (fun i => (x i).movingRows (u i) (v i) (hg i) (ha i)) := by
  have ht := h.diagonal hu hv
  have hi := Num.finIndex Γ k
  have hl := (h.liftFin k).letterCount Sigma.snd hi
  exact ⟨hl.add hl,(h.liftFin k).movingList Sigma.snd hi
    (fun z => ((x z.1).diagonal (u z.1) (v z.1)).subgroupGens z.2)
    ((ht.liftFin k).subgroupGens Sigma.snd hi)⟩

end PairData
end GI.RAM.Quartic.Focus

