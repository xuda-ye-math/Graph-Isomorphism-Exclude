module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Linear

@[expose] public section

/-!
# Recovering a rectangular map from its packed entries

Address the entry for one row and one column using the same ordered
product as in the packed basis, then form the columns of the map.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

theorem linear_coordinate {p n m : ℕ} [Fact p.Prime] {U V : Type}
    [AddCommGroup U] [Module (ZMod p) U] [AddCommGroup V] [Module (ZMod p) V]
    (a : Basis (Fin n) (ZMod p) U) (b : Basis (Fin m) (ZMod p) V)
    (T : U →ₗ[ZMod p] V) (r : Fin m) (s : Fin n) :
    (EvaluationRAM.Rectangle.basis a b).repr T (finProdFinEquiv (r,s)) =
      b.repr (T (a s)) r := by
  have e := finProdFinEquiv.symm_apply_apply (r,s)
  rw [EvaluationRAM.Rectangle.entry]
  exact congrArg (fun t : Fin m × Fin n => b.repr (T (a t.2)) t.1) e

variable {α : Type} {Γ : Formula.Context α}
    {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {U V : α → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod (p i)) (U i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {a : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (U i)}
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (V i)}
    {T : ∀ i, U i →ₗ[ZMod (p i)] V i}

section

variable {X : α → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module (ZMod (p i)) (X i)]
    {B : ∀ i, Basis (Fin (m i*n i)) (ZMod (p i)) (X i)} {x : ∀ i, X i}
    {f : ∀ i, Fin (n i) → V i} (hn : Num Γ n) (hb : Shown Γ b)
    (he : ∀ i r s, (B i).repr (x i) (finProdFinEquiv (r,s)) = (b i).repr (f i s) r)
    (h : Word Γ (fun i => vector (B i) (x i)))
include hn he h

theorem flatEntry (r : ∀ i, Fin (m i)) (s : ∀ i, Fin (n i))
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val)) :
    Coeff Γ (fun i => (b i).repr (f i (s i)) (r i)) := by
  let j := fun i => finProdFinEquiv (r i,s i)
  have hj : Num Γ (fun i => (j i).val) := hs.add (hn.mul hr)
  exact (basis_residue (c := B) (v := x) (r := j) h hj).congr fun i => he i (r i) (s i)

include hb

theorem flatColumn (s : ∀ i, Fin (n i)) (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => vector (b i) (f i (s i))) :=
  pack_residues b (fun i => f i (s i)) hb.size
    (flatEntry (Γ := Γ.bindFin m) (p := fun z => p z.1)
      (V := fun z => V z.1) (X := fun z => X z.1) (m := fun z => m z.1)
      (b := fun z => b z.1) (f := fun z => f z.1) (x := fun z => x z.1)
      (B := fun z => B z.1) (hn.liftFin m) (fun z => he z.1) (h.liftFin m)
      Sigma.snd (fun z => s z.1) (Num.finIndex Γ m) (hs.liftFin m))

theorem flatTable : Word (Γ.bindFin n) (fun z => vector (b z.1) (f z.1 z.2)) :=
  flatColumn (Γ := Γ.bindFin n) (p := fun z => p z.1)
    (V := fun z => V z.1) (X := fun z => X z.1)
    (f := fun z => f z.1) (x := fun z => x z.1) (B := fun z => B z.1)
    (hn.liftFin n) (hb.liftFin n) (fun z => he z.1) (h.liftFin n) Sigma.snd (Num.finIndex Γ n)

end

theorem Shown.linearMap (ha : Shown Γ a) (hb : Shown Γ b) (T : ∀ i, U i →ₗ[ZMod (p i)] V i)
    (h : Word Γ (fun i => vector (EvaluationRAM.Rectangle.basis (a i) (b i)) (T i))) :
    Map Γ a b T := by
  refine ⟨ha,hb,ha.collect b (fun i => T i) ?_⟩
  exact flatTable (B := fun i => EvaluationRAM.Rectangle.basis (a i) (b i))
    (X := fun i => U i →ₗ[ZMod (p i)] V i) (x := T)
    (f := fun i j => T i (a i j)) ha.size hb
    (fun i => linear_coordinate (a i) (b i) (T i)) h

theorem Map.inverseMap (h : Map Γ a b T) (S : ∀ i, V i →ₗ[ZMod (p i)] U i)
    (left : ∀ i, Function.LeftInverse (S i) (T i))
    (right : ∀ i, Function.RightInverse (S i) (T i)) : Map Γ b a S := by
  refine ⟨h.target,h.source,h.target.collect a (fun i => S i) ?_⟩
  apply (h.liftFin m).back (fun z => (left z.1).injective)
    (fun z => S z.1 (b z.1 z.2))
  exact ((h.target.liftFin m).entry Sigma.snd (Num.finIndex Γ m)).congr fun z =>
    congrArg (vector (b z.1)) (right z.1 _).symm

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
