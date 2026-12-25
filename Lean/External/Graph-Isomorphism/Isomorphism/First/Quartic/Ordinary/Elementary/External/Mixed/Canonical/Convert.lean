module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Canonical.Reindex

@[expose] public section

/-!
# Converting a row endomorphism to and from its matrix
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Standard

open Formula GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite


abbrev opposite {K W : Type} [Field K] [AddCommGroup W] [Module K W] :
    RowEnd K W →ₗ[K] End K W := (opLinearEquiv K).symm.toLinearMap

variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ}
    [∀ a, Fact (p a).Prime] {V : α → Type}
    [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    (b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (V a))
    (hp : Num Γ p) (hn : Num Γ n)

variable [∀ a, FiniteDimensional (ZMod (p a)) (V a)]

include hp hn

theorem units : Word Γ (fun i => Elimination.rows
    (Coordinates.fromBasis (b i)).endomorphisms.tests
    ((Coordinates.fromBasis (rowEndBasis (b i))).gens.map opposite)) := by
  let m := fun a => n a * n a
  have hv := unit_matrix (p := fun z : Σ i, Fin (m i) => p z.1) (V := fun z => V z.1)
    (n := fun z => n z.1) (fun z => b z.1) (hp.liftFin m) (hn.liftFin m)
    Sigma.snd (Num.finIndex Γ m)
  have h := Operators.Full.pack (Γ := Γ.bindFin m) (p := fun z => p z.1) (V := fun z => V z.1)
    (fun z => Coordinates.fromBasis (b z.1)) (fun z => (rowEndBasis (b z.1) z.2).unop)
    ((Nonunit.basis_width b hn).liftFin m) hv
  exact columns (p := p) (n := m) (V := fun i => RowEnd (ZMod (p i)) (V i))
    (W := fun i => End (ZMod (p i)) (V i)) (fun i => rowEndBasis (b i)) (hn.mul hn)
    (fun i => (Coordinates.fromBasis (b i)).endomorphisms.tests) (fun _ => opposite) h

theorem width : Num Γ (fun i => (Coordinates.fromBasis (b i)).endomorphisms.tests.length) :=
  Elimination.width (Operators.Full.identity (p := p) (V := V)
    (fun i => Coordinates.fromBasis (b i)) (Nonunit.basis_width b hn) (Nonunit.basis_rows b hp hn))

variable (T : ∀ i, RowEnd (ZMod (p i)) (V i))

theorem pack (ht : Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (b i)).tests
      ((Coordinates.fromBasis (b i)).gens.map (T i).unop))) :
    Word Γ (fun i => Elimination.row (Coordinates.fromBasis (rowEndBasis (b i))).tests (T i)) := by
  have raw := Operators.Full.pack (p := p) (V := V) (fun i => Coordinates.fromBasis (b i))
    (fun i => (T i).unop) (Nonunit.basis_width b hn) ht
  exact Nonunit.pull (fun _ => opposite) (fun i => (Coordinates.fromBasis (b i)).endomorphisms)
    (fun i => rowEndBasis (b i)) hp (width b hp hn) (hn.mul hn) (units b hp hn)
    (fun _ => MulOpposite.unop_injective) T raw

theorem unpack (ht : Word Γ (fun i =>
      Elimination.row (Coordinates.fromBasis (rowEndBasis (b i))).tests (T i))) :
    Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (b i)).tests
      ((Coordinates.fromBasis (b i)).gens.map (T i).unop)) := by
  have raw := Nonunit.push (fun _ => opposite) (fun i => (Coordinates.fromBasis (b i)).endomorphisms)
    (fun i => rowEndBasis (b i)) hp (width b hp hn) (hn.mul hn) (units b hp hn) T ht
  exact Operators.Full.images (p := p) (V := V) (fun i => Coordinates.fromBasis (b i))
    (fun i => (T i).unop) (Nonunit.basis_width b hn) (Nonunit.basis_rows b hp hn) raw

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Standard

