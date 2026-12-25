module

public import GIMachine.Quartic.Affine.Nonunit.Embedding
public import GIMachine.Quartic.Affine.Operators.Full
public import GIMachine.Quartic.Elimination.Reduce
public import GIReduce.Position.Batches.Canonical

@[expose] public section

/-!
# Reading canonical echelon rows from any list spanning a subspace
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Standard

open Formula GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite


variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ}
    [∀ a, Fact (p a).Prime] {V : α → Type}
    [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    (b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (V a))
    (hp : Num Γ p) (hn : Num Γ n)


include hn in
theorem columns {W : α → Type} [∀ a, AddCommGroup (W a)] [∀ a, Module (ZMod (p a)) (W a)]
    (cs : ∀ i, List (W i →ₗ[ZMod (p i)] ZMod (p i))) (T : ∀ i, V i → W i)
    (h : Word (Γ.bindFin n) (fun z => Elimination.row (cs z.1) (T z.1 (b z.1 z.2)))) :
    Word Γ (fun i => Elimination.rows (cs i) ((Coordinates.fromBasis (b i)).gens.map (T i))) := by
  let l := fun i => List.finRange (n i)
  let k := fun i => (l i).length
  have hk : Num Γ k := hn.congr fun _ => List.length_finRange.symm
  let m : (Σ i, Fin (k i)) → Σ i, Fin (n i) := fun z => ⟨z.1,(l z.1).get z.2⟩
  have w : Word (Γ.bindFin k)
      (fun z => Elimination.row (cs z.1) (T z.1 (b z.1 ((l z.1).get z.2)))) := by
    apply h.pull m id
    rintro (_|j) z
    · change ones (z.2.val+1) = ones (((l z.1).get z.2).val+1)
      simp only [l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
    rfl
  apply (Elimination.map_rows (p := p) (V := W) (l := l)
    (cs := cs) (fun i j => T i (b i j)) hk w).congr
  intro i
  change _ = Elimination.rows _ (((l i).map (b i)).map (T i))
  rw [List.map_map]
  rfl

include hp hn in
set_option maxHeartbeats 850000 in
theorem canonical (l : ∀ i, List (V i))
    (h : Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (b i)).tests (l i))) :
    Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (b i)).tests
      (canonicalBasisRows (l i) (b i))) := by
  let cs := fun i => (Coordinates.fromBasis (b i)).tests
  let R := fun i => reduceRows (l i) (cs i)
  let T := fun i => (LinearMap.id - R i : V i →ₗ[ZMod (p i)] V i)
  have width := Nonunit.basis_width b hn
  have bv := Nonunit.basis_row (p := fun z : Σ i, Fin (n i) => p z.1)
    (V := fun z => V z.1) (n := fun z => n z.1) (fun z => b z.1)
    Sigma.snd (hp.liftFin n) (hn.liftFin n) (Num.finIndex Γ n)
  have red := Elimination.reduceRows (fun z => cs z.1) (fun z => l z.1)
    (fun z => b z.1 z.2) (hp.liftFin n) (width.liftFin n) (h.liftFin n) bv
  have rows := Elimination.sub_row (p := fun z : Σ i, Fin (n i) => p z.1)
    (V := fun z => V z.1) (ds := fun z => cs z.1)
    (x := fun z => b z.1 z.2) (y := fun z => R z.1 (b z.1 z.2)) (hp.liftFin n) bv red
  have c := columns b hn cs (fun i => T i) rows
  exact Elimination.echelon cs (fun i => canonicalRows (l i) (b i)) hp width c

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Standard

