module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Cyclic
public import GIMachine.First.Quartic.Restriction.Offset

@[expose] public section

/-!
# Ordered rank-one rows for the mixed transport problem

The list is the product of the given vector occurrences and all basis
probes. The target uses the full right tail, including the representative
of the relaxed coset.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination

open GI.FiniteAlgebra (cyclicRows ProjectiveRight)

theorem endRows_eq {p n : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (b : Basis (Fin n) (ZMod p) V) (xs : List V) :
    ProjectiveRight.endRows b xs =
      (xs ×ˢ List.finRange n).map fun q => (b.coord q.2).smulRight q.1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.product_cons,List.map_append,List.map_map,← ih]
    rfl

variable {α β : Type} {Γ : Formula.Context α} {x : α → Prime.Job}

variable (h : Prime.Seen Γ x)
include h

theorem endRows (xs : ∀ i, List (x i).N.V) (hx : Word Γ (fun i => (x i).rows (xs i))) :
    Word Γ (fun i => Elimination.rows (units (x i).b).tests
      (ProjectiveRight.endRows (x i).b (xs i))) := by
  let l := fun i => List.finRange (x i).N.n
  let k := fun i => (xs i ×ˢ l i).length
  have hn : Num Γ (fun i => (l i).length) := h.n.congr fun _ => List.length_finRange.symm
  have hm := Elimination.count (p := fun i => (x i).B.p)
    (V := fun i => (x i).N.V) (cs := fun i => (x i).r.tests) (xs := xs) hx
  have hk : Num Γ k := (hm.mul hn).congr (fun _ => (List.length_product _ _).symm)
  let s := fun z : Σ i, Fin (k i) => Restriction.source (xs z.1) (l z.1) z.2
  let t := fun z : Σ i, Fin (k i) => Restriction.position (xs z.1) (l z.1) z.2
  have hi : Num (Γ.bindFin k) (fun z => (s z).val) :=
    Restriction.source_num (Γ := Γ.bindFin k) (l := fun z => xs z.1) (b := fun z => l z.1)
      (i := Sigma.snd) (hn.liftFin k) (Num.finIndex Γ k)
  have hj : Num (Γ.bindFin k) (fun z => ((l z.1).get (t z)).val) := by
    apply (Restriction.position_num (Γ := Γ.bindFin k) (l := fun z => xs z.1)
      (b := fun z => l z.1) (i := Sigma.snd) (hn.liftFin k) (Num.finIndex Γ k)).congr
    intro z
    simp only [l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
    rfl
  have hv := Elimination.row_at (Γ := Γ.bindFin k) (p := fun z => (x z.1).B.p)
    (V := fun z => (x z.1).N.V) (cs := fun z => (x z.1).r.tests)
    (xs := fun z => xs z.1) ((width h).liftFin k) (hx.liftFin k) (i := s) hi
  have ht := rank (h.liftFin k) (fun z => (xs z.1).get (s z)) hv
    (fun z => (l z.1).get (t z)) hj
  simp only [endRows_eq]
  apply Elimination.map_rows (p := fun i => (x i).B.p)
    (V := fun i => End (ZMod (x i).B.p) (x i).N.V)
    (l := fun i => xs i ×ˢ l i) (cs := fun i => (units (x i).b).tests)
    (fun i q => ((x i).b.coord q.2).smulRight q.1) hk
  apply ht.congr
  intro z
  simp only [Restriction.source_position]
  rfl

theorem source :
    Word Γ (fun i => Elimination.rows (units (x i).b).tests
      (ProjectiveRight.endRows (x i).b (cyclicRows (x i).N.a (x i).N.x))) :=
  endRows h _ (cyclic h (fun i => (x i).N.x) h.source)

theorem target (g : ∀ i, (x i).N.A.ambient) (hn : Num Γ (fun i => (x i).a.width))
    (hg : Scan.Table Γ (fun i => (x i).amb (g i))) :
    Word Γ (fun i => Elimination.rows (units (x i).b).tests
      ((x i).N.D.action.shiftedRows (x i).b (cyclicRows (x i).N.a (x i).N.y) (g i))) := by
  have hi : Scan.Table Γ (fun i => (x i).amb (g i)⁻¹) :=
    Word.congr (hg.inv hn) (fun _ => by simp only [map_inv])
  let xs := fun i => cyclicRows (x i).N.a (x i).N.y
  have hs := shift h (fun i => (g i)⁻¹) hi xs (cyclic h (fun i => (x i).N.y) h.target)
  exact endRows h (fun i => (xs i).map ((x i).N.D.action.act (g i)⁻¹).toLinearMap) hs

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

