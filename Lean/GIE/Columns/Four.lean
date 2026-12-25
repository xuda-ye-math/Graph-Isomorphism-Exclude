module

public import GIE.Columns.Units
public import GIE.Columns.Packet

@[expose] public section

/-! # Fourth moments at retained names and their matrix entries -/

noncomputable section
namespace GIE.Columns

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.FiniteAlgebra GIE.Transport GIE.Wire

variable {α : Type} {Γ : Context α} {n m u p : α → ℕ}

theorem fourth_entry {K : Type} [Field K] {w k : ℕ} (A : Family (Fin w))
    (f : Fin k → Name w) (z : Fin ((k*k)*(k*k))) :
    (tens K k).encode (fourth (rows K A f)) z =
      entry K A (square (square f) ((fourIndex k).symm z)) := by
  rw [fourth,doubled_rows]
  exact gram K A (square f) _ _

variable [∀ i, Fact (p i).Prime] {A : ∀ i, Support (u i)}
  {l : ∀ i, List (Name (u i))} {g : ∀ i, Equiv.Perm (Fin (u i))}

theorem fourth_word (hp : Num Γ p) (hu : Num Γ u) (ha : Listed Γ A)
    (hl : Written Γ l) (hg : Scan.Table Γ g) :
    Word Γ (fun i => Elimination.row (tens (ZMod (p i)) (l i).length).coords.tests
      (fourth (rows (ZMod (p i)) (A i).family (shifted (g i) (l i).get)))) := by
  let n i := (l i).length
  let b i := (n i*n i)*(n i*n i)
  let q := fun z : Σ i, Fin (b i) => (fourIndex (n z.1)).symm z.2
  have r := hl.count.mul hl.count
  have s := hu.liftFin b
  have d := four_digits (x := Sigma.snd) (hl.count.liftFin b) (Num.finIndex Γ b)
  have name (j : ∀ z : Σ i, Fin (b i), Fin (n z.1)) (hj : Num (Γ.bindFin b) (fun z => (j z).val)) :=
    push_word s (hg.liftFin b) (read_entry (hl.liftFin b) (j := j) hj)
  have e := join s
    (join s (name (fun z => (q z).1.1) d.1) (name (fun z => (q z).1.2) d.2.1))
    (join s (name (fun z => (q z).2.1) d.2.2.1) (name (fun z => (q z).2.2) d.2.2.2))
  have mom := moment_entry (Γ := Γ.bindFin b) (p := fun z => p z.1)
    (A := fun z => A z.1) (hp.liftFin b) s (ha.liftFin b) e
  apply write_row (V := fun i => Tensors (ZMod (p i)) (Fin (n i))) (p := p)
    (fun i => tens (ZMod (p i)) (n i))
    (fun i => fourth (rows (ZMod (p i)) (A i).family (shifted (g i) (l i).get))) (r.mul r)
  exact mom.congr fun z => (fourth_entry (K := ZMod (p z.1)) (A z.1).family
    (shifted (g z.1) (l z.1).get) z.2).symm

theorem tensor_image (D : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (ZMod (p i)))
    (hp : Num Γ p) (hn : Num Γ n)
    (h : let k := fun i => (n i*n i)*(n i*n i)
         let m := fun z : Σ i, Fin (k i) => k z.1
         ∀ a b : (z : Σ y, Fin (m y)) → Fin (n z.1.1),
           Num ((Γ.bindFin k).bindFin m) (fun z => (a z).val) →
           Num ((Γ.bindFin k).bindFin m) (fun z => (b z).val) →
           Coeff ((Γ.bindFin k).bindFin m) (fun z => D z.1.1 (a z) (b z))) :
    Word Γ (fun i => Elimination.rows (tens (ZMod (p i)) (n i)).coords.tests
      ((tens (ZMod (p i)) (n i)).coords.gens.map (liftMatrix (D i)))) := by
  let k := fun i => (n i*n i)*(n i*n i)
  let m := fun z : Σ i, Fin (k i) => k z.1
  let v := fun z : Σ y, Fin (m y) => (fourIndex (n z.1.1)).symm z.1.2
  let w := fun z : Σ y, Fin (m y) => (fourIndex (n z.1.1)).symm z.2
  have s := (hn.liftFin k).liftFin m
  have r := (hp.liftFin k).liftFin m
  have a := four_digits (x := fun z => z.1.2) s ((Num.finIndex Γ k).liftFin m)
  have b := four_digits (x := Sigma.snd) s (Num.finIndex (Γ.bindFin k) m)
  have a₁ := h (fun z => (v z).1.1) (fun z => (w z).1.1) a.1 b.1
  have a₂ := h (fun z => (v z).1.2) (fun z => (w z).1.2) a.2.1 b.2.1
  have a₃ := h (fun z => (v z).2.1) (fun z => (w z).2.1) a.2.2.1 b.2.2.1
  have a₄ := h (fun z => (v z).2.2) (fun z => (w z).2.2) a.2.2.2 b.2.2.2
  have l := hn.mul hn
  apply image_word (V := fun i => Tensors (ZMod (p i)) (Fin (n i))) (p := p)
    (fun i => tens (ZMod (p i)) (n i)) (fun i => liftMatrix (D i)) (l.mul l)
  exact ((a₁.mul a₂ r).mul (a₃.mul a₄ r) r).congr fun z =>
    (tens_unit (D z.1.1) z.1.2 z.2).symm

end GIE.Columns
