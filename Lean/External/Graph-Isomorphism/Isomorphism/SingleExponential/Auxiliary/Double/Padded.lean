module

public import Isomorphism.SingleExponential.Auxiliary.Double.Base
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Canonical.Convert
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Conjugate
public import GIReduce.Auxiliary.SingleExponential.Span

@[expose] public section

/-!
# The endomorphism algebra and the two displayed projections

Postcomposition changes the single nonzero column of a matrix unit.
Precomposition is multiplication in the opposite endomorphism algebra.
The projection itself is computed by ordered elimination on each
vector of the original basis.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed

open GI.Position.Batches Ordinary Elimination RestoreRAM

namespace Padded

section

variable {p n : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (b : Basis (Fin n) (ZMod p) V)

abbrev probes := (Coordinates.fromBasis b).tests
abbrev columns := (Coordinates.fromBasis (rowEndBasis b)).tests

theorem opposite (T : End (ZMod p) V) :
    row (columns b) (op T) = row (units b).tests T := by
  simp only [columns,row,values,Coordinates.fromBasis,units,rowEndBasis,unitsBasis,
    List.map_map,Function.comp_def,Basis.coord_apply]
  rfl

end

variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)) (hp : Num Γ p) (hn : Num Γ n)

include hp hn

set_option maxHeartbeats 600000 in
theorem projected (l : ∀ i, List (V i))
    (h : Word Γ (fun i => rows (probes (b i)) (l i))) :
    Word Γ (fun i => row (units (b i)).tests (projection (b i) (l i))) := by
  let _ : ∀ i, FiniteDimensional (ZMod (p i)) (V i) := fun i => Module.Finite.of_basis (b i)
  let cs := fun i => probes (b i)
  let R := fun i => GI.FiniteAlgebra.reduceRows (l i) (cs i)
  let P := fun i => projection (b i) (l i)
  have width := Nonunit.basis_width b hn
  have bv := Nonunit.basis_row (p := fun z : Σ i, Fin (n i) => p z.1)
    (V := fun z => V z.1) (n := fun z => n z.1) (fun z => b z.1)
    Sigma.snd (hp.liftFin n) (hn.liftFin n) (Num.finIndex Γ n)
  have red := Elimination.reduceRows (fun z => cs z.1) (fun z => l z.1)
    (fun z => b z.1 z.2) (hp.liftFin n) (width.liftFin n) (h.liftFin n) bv
  have diff := Elimination.sub_row (p := fun z : Σ i, Fin (n i) => p z.1)
    (V := fun z => V z.1) (ds := fun z => cs z.1)
    (x := fun z => b z.1 z.2) (y := fun z => R z.1 (b z.1 z.2)) (hp.liftFin n) bv red
  have imgs := Standard.columns b hn cs (fun i => P i) diff
  exact (Standard.pack b hp hn (fun i => op (P i)) imgs).congr fun i => opposite (b i) (P i)

omit hp in
theorem rank (v : ∀ i, V i) (hv : Word Γ (fun i => row (probes (b i)) (v i)))
    (k : ∀ i, Fin (n i)) (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => row (units (b i)).tests (((b i).coord (k i)).smulRight (v i))) := by
  let m := fun i => n i * n i
  obtain ⟨hj,hl⟩ := indices (Γ := Γ.bindFin m) (m := fun z => n z.1) (hn.liftFin m)
    (fun z => z.2) (Num.finIndex Γ m)
  have hq := basis_residue (p := fun z : Σ i, Fin (m i) => p z.1) (V := fun z => V z.1)
    (c := fun z => b z.1) (v := fun z => v z.1) (hv.liftFin m) (r := fun z => z.2.divNat) hj
  apply pack_residues (k := m) (p := p) (V := fun i => End (ZMod (p i)) (V i))
    (fun i => unitsBasis (b i)) (fun i => ((b i).coord (k i)).smulRight (v i)) (hn.mul hn)
  exact (Coeff.iteEq (hk.liftFin m) hl hq (Coeff.zero _ _)).congr
    (fun z => (rank_entry (b z.1) (v z.1) (k z.1) z.2).symm)

end Padded

end GI.RAM.Auxiliary.SingleExponential.Double
