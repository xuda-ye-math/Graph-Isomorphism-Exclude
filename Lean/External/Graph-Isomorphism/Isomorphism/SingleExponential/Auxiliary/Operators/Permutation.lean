module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Input

@[expose] public section

/-!
# Generator permutations on primitive central labels

Apply each generator to each displayed label and locate the unique
equal output row. This also numbers arbitrary displayed labels.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.EscapeRAM.Input

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM Equiv
open First.Quartic.Inflation.Affine.Mixed GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators.Escape

variable {α : Type} {Γ : Formula.Context α}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {X G F A : α → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Group (G i)] [∀ i, Field (F i)] [∀ i, Ring (A i)]
    [∀ i, Algebra (ZMod (p i)) (F i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    [∀ i, Algebra (F i) (A i)] [∀ i, IsScalarTower (ZMod (p i)) (F i) (A i)]
    {d : ∀ i, Tables.Subset.Domain (X i)} {π : ∀ i, G i →* Perm (X i)}
    {ρ : ∀ i, G i →* A i ≃ₐ[F i] A i} {l : ∀ i, List (G i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    (h : Input Γ d π ρ l b)
include h

variable [∀ i, Finite (A i)] [∀ i, IsSemisimpleRing (A i)]
open GI.Auxiliary.SingleExponential.Operators.LabelOrder

theorem index (e : ∀ i, Label (A i)) (he : Word Γ (fun i => vector (b i) (e i).val)) :
    Num Γ (fun i => (number (b i) (e i)).val) := by
  let k := fun i => (values (b i)).length
  let r := fun i j => ((values (b i)).get j).val
  have t := Inspect.equal (Γ := Γ.bindFin k) (fun z => axes (b z.1))
    (fun z => (e z.1).val) (fun z => r z.1 z.2) (he.liftFin k)
    ((h.liftFin k).atIndex Sigma.snd (Num.finIndex Γ k))
  apply firstFin (p := fun i j => (e i).val = r i j) h.count t
  · intro i
    exact congrArg Subtype.val (get_number (b i) (e i)).symm
  intro i j lt eq
  apply Nat.ne_of_lt lt
  exact congrArg Fin.val ((number_get (b i) j).symm.trans
    (congrArg (number (b i)) (Subtype.ext eq.symm)))

abbrev action {p n : ℕ} [Fact p.Prime] {A F G : Type} [Ring A] [Algebra (ZMod p) A]
    [Field F] [Algebra F A] [Group G] [Finite A] [IsSemisimpleRing A]
    (b : Basis (Fin n) (ZMod p) A) (ρ : G →* A ≃ₐ[F] A) :=
  (number b).permCongrHom.toMonoidHom.comp (GI.Auxiliary.SingleExponential.Operators.Escape.labels ρ)

theorem moved (g : ∀ i, G i)
    (hg : Scan.Table Γ (fun i => ShortRAM.action (π i) (d i) (g i)))
    (j : ∀ i, Fin (values (b i)).length) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (action (b i) (ρ i) (g i) (j i)).val) := by
  let e := fun i => (values (b i)).get (j i)
  exact h.index (fun i => GI.Auxiliary.SingleExponential.Operators.Escape.labels (ρ i) (g i) (e i))
    ((h.atLabel g hg).apply (fun i => (e i).val) (h.atIndex j hj))

theorem table (g : ∀ i, G i)
    (hg : Scan.Table Γ (fun i => ShortRAM.action (π i) (d i) (g i))) :
    Scan.Table Γ (fun i => action (b i) (ρ i) (g i)) := by
  let k := fun i => (values (b i)).length
  apply Scan.table h.count
  exact (h.liftFin k).moved (fun z => g z.1) (hg.liftFin k) Sigma.snd (Num.finIndex Γ k)

theorem permutations : PermList Γ (fun i => (l i).map (action (b i) (ρ i))) := by
  let u := fun i => ShortRAM.action (π i) (d i)
  let k := fun i => (l i).length
  apply Atom.Probe.mapTables (l := l) _ (Atom.Probe.count (l := l) (f := fun i => u i) h.perms)
  exact (h.liftFin k).table (fun z => (l z.1).get z.2)
    (Atom.Probe.entries (l := l) (f := fun i => u i) h.perms h.degree)

end GI.RAM.Auxiliary.SingleExponential.EscapeRAM.Input
