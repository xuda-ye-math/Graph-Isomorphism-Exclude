module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.End

@[expose] public section

/-!
# Matrix units under a visible projective action

Each entry of a conjugated matrix unit requires one forward action
column and one inverse action column. The row conversion uses the
same product equivalence that indexes the linear question.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination

theorem indices {α : Type} {Γ : Formula.Context α} {m n : α → ℕ}
    (hn : Num Γ n) (j : ∀ i, Fin (m i*n i)) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (j i).divNat.val) ∧ Num Γ (fun i => (j i).modNat.val) :=
  ⟨Atom.Prime.divide hj hn,
    (hj.sub (hn.mul (Atom.Prime.divide hj hn))).congr (fun _ => Nat.mod_eq_sub_mul_div.symm)⟩

variable {α β : Type} {Γ : Formula.Context α} {x : α → Prime.Job}

variable (h : Prime.Seen Γ x)
include h

omit h in
theorem coord (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).row (v i)))
    (j : ∀ i, Fin (x i).N.n) (hj : Num Γ (fun i => (j i).val)) :
    Coeff Γ (fun i => (x i).b.repr (v i) (j i)) :=
  basis_residue (c := fun i => (x i).b) (v := v) hv (r := j) hj

theorem rank (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).row (v i)))
    (k : ∀ i, Fin (x i).N.n) (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => Elimination.row (units (x i).b).tests (((x i).b.coord (k i)).smulRight (v i))) := by
  let n := fun i => (x i).N.n * (x i).N.n
  let H := h.liftFin n
  obtain ⟨hj,hl⟩ := indices (Γ := Γ.bindFin n) (m := fun z => (x z.1).N.n) H.n (fun z => z.2) (Num.finIndex Γ n)
  have hq := coord (Γ := Γ.bindFin n) (x := fun z => x z.1) (fun z => v z.1) (hv.liftFin n) (fun z => z.2.divNat) hj
  apply pack_residues (k := n) (p := fun i => (x i).B.p)
    (V := fun i => End (ZMod (x i).B.p) (x i).N.V) (fun i => unitsBasis (x i).b)
    (fun i => ((x i).b.coord (k i)).smulRight (v i)) (h.n.mul h.n)
  exact (Coeff.iteEq (hk.liftFin n) hl hq (Coeff.zero _ _)).congr
    (fun z => (rank_entry (x z.1).b (v z.1) (k z.1) z.2).symm)

variable (g : ∀ i, (x i).N.A.ambient)
    (hg : Scan.Table Γ (fun i => (x i).amb (g i)))
include hg

theorem conjugateRow (k : ∀ i, Fin ((x i).N.n * (x i).N.n))
    (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => Elimination.row (units (x i).b).tests
      (((x i).N.D.action.act (g i)).conj (unitsBasis (x i).b (k i)))) := by
  obtain ⟨hr,hc⟩ := indices (m := fun i => (x i).N.n) h.n k hk
  let n := fun i => (x i).N.n * (x i).N.n
  let H := h.liftFin n
  obtain ⟨hj,hl⟩ := indices (Γ := Γ.bindFin n) (m := fun z => (x z.1).N.n) H.n (fun z => z.2) (Num.finIndex Γ n)
  have hf := h.action g (fun i => (k i).divNat) hg hr
  have hi := inverseAt H (fun z => g z.1) (hg.liftFin n)
    (fun z => (x z.1).b z.2.modNat) (atBasis H (fun z => z.2.modNat) hl)
  have h₁ := coord (Γ := Γ.bindFin n) (x := fun z => x z.1) _ hi (fun z => (k z.1).modNat) (hc.liftFin n)
  have h₂ := coord (Γ := Γ.bindFin n) (x := fun z => x z.1) _ (hf.liftFin n) (fun z => z.2.divNat) hj
  apply pack_residues (k := n) (p := fun i => (x i).B.p)
    (V := fun i => End (ZMod (x i).B.p) (x i).N.V) (fun i => unitsBasis (x i).b)
    (fun i => ((x i).N.D.action.act (g i)).conj (unitsBasis (x i).b (k i))) (h.n.mul h.n)
  exact (h₁.mul h₂ H.prime).congr (fun z => (conjugate_entry (x z.1).b ((x z.1).N.D.action.act (g z.1)) (k z.1) z.2).symm)

theorem conjugateMatrix :
    Word Γ (fun i => Elimination.rows (units (x i).b).tests
      ((units (x i).b).gens.map ((x i).N.D.action.act (g i)).conj.toLinearMap)) := by
  let n := fun i => (x i).N.n * (x i).N.n
  let l := fun i => List.finRange (n i)
  let k := fun i => (l i).length
  have hk : Num Γ k := (h.n.mul h.n).congr fun _ => List.length_finRange.symm
  have hj : Num (Γ.bindFin k) (fun z => ((l z.1).get z.2).val) :=
    (Num.finIndex Γ k).congr (fun _ => by
      simp only [l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast])
  have ht := conjugateRow (h.liftFin k) (fun z => g z.1) (hg.liftFin k)
    (fun z => (l z.1).get z.2) hj
  apply (Elimination.map_rows (p := fun i => (x i).B.p)
    (V := fun i => End (ZMod (x i).B.p) (x i).N.V)
    (l := l) (cs := fun i => (units (x i).b).tests)
    (fun i j => ((x i).N.D.action.act (g i)).conj (unitsBasis (x i).b j)) hk ht).congr
  intro i
  change _ = Elimination.rows (units (x i).b).tests
    (((l i).map (unitsBasis (x i).b)).map ((x i).N.D.action.act (g i)).conj.toLinearMap)
  rw [List.map_map]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

