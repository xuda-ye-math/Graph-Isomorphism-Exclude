module

public import Isomorphism.SingleExponential.Auxiliary.Projection.Input

@[expose] public section

/-!
# Success of a projected transporter test

Compare the same source and target at the identity and at every
generator. A success exposes the shift unit in the original algebra.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.ProjectionRAM

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Projected
open Formula First First.Image GI.RAM.Quartic BasisRAM

structure Test {α : Type} (Γ : Formula.Context α) (q : α → Board)
    (S : ∀ i, (q i).StageAt) (e : ∀ i, IndexedBasis (q i).F (S i).E)
    (y : ∀ i, (q i).V) : Prop where
  input : Visible Γ q
  other : Correction Γ (fun i => (q i).b) (fun i => (e i).2)
  target : Word Γ (fun i => (q i).vec (y i))

namespace Test

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {q : α → Board}
    {S : ∀ i, (q i).StageAt} {e : ∀ i, IndexedBasis (q i).F (S i).E}
    {y : ∀ i, (q i).V} (h : Test Γ q S e y)
include h

theorem weaken {f : β → α} (z : Inclusion Γ Δ f) :
    Test Δ (fun i => q (f i)) (fun i => S (f i)) (fun i => e (f i)) (fun i => y (f i)) :=
  ⟨h.input.weaken z,h.other.weaken z,h.target.weaken z⟩

theorem reindex (f : β → α) :
    Test (Γ.reindex f) (fun i => q (f i)) (fun i => S (f i))
      (fun i => e (f i)) (fun i => y (f i)) :=
  h.weaken (f := f) ⟨id,fun _ _ => rfl⟩

theorem liftFin (k : α → ℕ) :
    Test (Γ.bindFin k) (fun z => q z.1) (fun z => S z.1) (fun z => e z.1) (fun z => y z.1) :=
  h.weaken (f := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem at_label (g : ∀ i, (q i).G)
    (hg : Word Γ (fun i => (q i).op ((q i).A.action (g i)).val)) :
    Word Γ (fun i => unitCode (q i).a.2 ((q i).test (S i) (e i) (y i) (g i))) :=
  h.input.left.first (A := fun i => (q i).A) h.other (fun i => (q i).x) y
    h.input.source h.target g hg

theorem at_index (j : ∀ i, Fin (q i).l.length) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => unitCode (q i).a.2
      ((q i).test (S i) (e i) (y i) ((q i).l.get (j i)))) :=
  h.at_label _ (h.input.get j hj)

theorem identity :
    Word Γ (fun i => unitCode (q i).a.2 ((q i).test (S i) (e i) (y i) 1)) :=
  h.at_label _ h.input.identity

theorem passed : Num Γ (fun i => bit ((q i).passed (S i) (e i) (y i))) := by
  let k := fun i => (q i).l.length
  have w := (h.liftFin k).at_index Sigma.snd (Num.finIndex Γ k)
  exact bit_and (present h.identity)
    (BasisRAM.allFin (P := fun i j =>
      ((q i).test (S i) (e i) (y i) ((q i).l.get j)).isSome = true)
      h.input.count (present w))

theorem shift (t : ∀ i, (S i).Passes (y i) (q i).l)
    (ht : ∀ i, (q i).trial (S i) (e i) (y i) = Stage.Trial.pass (t i)) :
    Word Γ (fun i => (q i).unit (t i).unit.val) :=
  value h.identity (fun i => (t i).unit) (fun i =>
    (passes (S := S i) (q i).d (q i).b (q i).a.2 (e i).2 (y i) (q i).l
      (q i).hl (t i) (ht i)).1)

end Test

end GI.RAM.Auxiliary.SingleExponential.ProjectionRAM
