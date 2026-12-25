module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Grid

@[expose] public section

/-!
# Doubling the point and row domains

The tag of a point selects one of the two side actions. A row keeps
its tag too, and both row tags use the same permutation. Incidence
requires the tags to agree.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image GI.Faithful GI.Faithful.Linked

variable {α β : Type} {Γ : Context α} {d m s k n : α → ℕ}
    {G Q : α → Type} [∀ i, Group (G i)] [∀ i, Group (Q i)]
    {x : ∀ i, Linked.Paired (d i) (m i) (s i) (k i) (n i) (G i) (Q i)}


namespace PairData

theorem copies {H : α → Type} [∀ i, Group (H i)] {l : α → ℕ}
    (ρ : ∀ i, Fin 2 → RightAction (H i) (Fin (l i))) (g : ∀ i, H i) (hl : Num Γ l)
    (hs : ∀ r, Scan.Table Γ (fun i => (ρ i r).toPerm (g i))) :
    Scan.Table Γ (fun i => (Twin.copies (ρ i)).toPerm (g i)) := by
  let t := fun i => 2 * l i
  have hn := hl.liftFin t
  let a := fun z : Σ i, Fin (t i) => (finProdFinEquiv.symm z.2).1
  let b := fun z : Σ i, Fin (t i) => (finProdFinEquiv.symm z.2).2
  have ha : Num (Γ.bindFin t) (fun z => (a z).val) :=
    first (k := fun _ => 2) (w := Sigma.snd) hn (Num.finIndex Γ t)
  have hb : Num (Γ.bindFin t) (fun z => (b z).val) :=
    second (k := fun _ => 2) (w := Sigma.snd) hn (Num.finIndex Γ t)
  have hv := ha.iteEq (Num.const _ 0)
    (((hs 0).liftFin t).apply (j := b) hb) (((hs 1).liftFin t).apply (j := b) hb)
  apply Scan.table ((Num.const _ 2).mul hl)
  apply (hv.add (hn.mul ha)).congr
  intro z
  change (if (a z).val = 0 then ((ρ z.1 0).toPerm (g z.1) (b z)).val else
    ((ρ z.1 1).toPerm (g z.1) (b z)).val) + l z.1 * (a z).val =
    ((ρ z.1 (a z)).toPerm (g z.1) (b z)).val + l z.1 * (a z).val
  rcases (show a z = 0 ∨ a z = 1 by omega) with h|h <;> rw [h] <;> rfl

theorem double {H : α → Type} [∀ i, Group (H i)] {l : α → ℕ}
    (ρ : ∀ i, Fin 2 → RightAction (H i) (Fin (l i))) (s : ∀ i, List (H i)) (hl : Num Γ l)
    (hs : ∀ r, PermList Γ (fun i => (s i).map (ρ i r).toPerm)) :
    PermList Γ (fun i => (s i).map (Twin.copies (ρ i)).toPerm) := by
  let t := fun i => (s i).length
  apply Atom.Probe.mapTables (l := s) (fun i => (Twin.copies (ρ i)).toPerm)
    ((hs 0).count.congr fun _ => List.length_map _)
  exact copies (H := fun z : Σ i, Fin (t i) => H z.1) (l := fun z => l z.1) (fun z => ρ z.1) (fun z => (s z.1).get z.2) (hl.liftFin t)
    (fun r => Atom.Probe.entries (l := s) (f := fun i => (ρ i r).toPerm) (hs r) hl)

variable (h : PairData Γ x)
include h

theorem sides : Data Γ (fun i => (x i).sides) := by
  let a := fun i => 2 * k i
  let b := fun i => 2 * n i
  let l := fun z : Σ i, Fin (a i) => b z.1
  have ha := (Num.const _ 2).mul h.rowCount
  have hb := (Num.const _ 2).mul h.pointCount
  have hf : Word Γ (fun i => List.ofFn (fun _ : Fin (b i) => false)) := by
    apply letters hb
    exact (Num.const _ 0).congr (fun _ => by simp [bit])
  refine ⟨h.parameter,h.degree,h.topDegree,ha,hb,h.cover,h.top,h.numbered,
    double (fun i _ => (x i).B.rows) (fun i => (x i).numbered.gens) h.rowCount (fun _ => h.rows),
    double (fun i => (x i).B.side) (fun i => (x i).generators) h.pointCount h.side,hf,hf,?_⟩
  have hi := Num.finIndex Γ a
  have hj := Num.finIndex (Γ.bindFin a) l
  have hm := h.rowCount.liftFin a
  have hn := (h.pointCount.liftFin a).liftFin l
  have hr := (first (k := fun _ => 2) (w := Sigma.snd) hm hi).liftFin l
  have hs := first (k := fun _ => 2) (w := Sigma.snd) hn hj
  have ht := ((h.liftFin a).liftFin l).incidenceAt
    (fun z => (finProdFinEquiv.symm z.1.2).2) (fun z => (finProdFinEquiv.symm z.2).2)
    ((second (k := fun _ => 2) (w := Sigma.snd) hm hi).liftFin l)
    (second (k := fun _ => 2) (w := Sigma.snd) hn hj)
  apply square (f := fun i => (x i).sides.incidence) ha hb
  apply (bit_and (sameIndex (i := fun z => (finProdFinEquiv.symm z.1.2).1)
    (j := fun z => (finProdFinEquiv.symm z.2).1) hr hs) ht).congr
  intro z
  simp only [Linked.Paired.sides,Bool.and_eq_true,decide_eq_true_eq]

end PairData
end GI.RAM.Quartic.Focus

