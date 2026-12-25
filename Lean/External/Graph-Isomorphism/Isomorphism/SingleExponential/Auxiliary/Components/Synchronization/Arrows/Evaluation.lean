module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Layout

@[expose] public section

/-!
# Evaluating the pencil in the displayed coordinates

All products take place in the common corner. One inversion is needed
per correction and the remaining operations are a sum of the resulting
conjugates and the scalar inclusion.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Position.Batches GI.FiniteAlgebra Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate
open scoped GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber

namespace Pencil

namespace Layout

def value (a : Layout) (V : Fin a.k → a.Cˣ) (x : a.D) : a.C :=
  x.1.val + ∑ j, ((V j)⁻¹).val * (x.2 j).val * (V j).val

def UnitsRead {α : Type} (Γ : Context α) (a : α → Layout)
    (V : ∀ i, Fin (a i).k → (a i).Cˣ) : Prop :=
  Word (Γ.bindFin fun i => (a i).k) fun z => vector (a z.1).b (V z.1 z.2).val

theorem UnitsRead.liftFin {α : Type} {Γ : Context α} {a : α → Layout}
    {V : ∀ i, Fin (a i).k → (a i).Cˣ} (h : UnitsRead Γ a V) (n : α → ℕ) :
    UnitsRead (Γ.bindFin n) (fun z => a z.1) (fun z => V z.1) := by
  unfold UnitsRead at *
  apply h.pull (Δ := (Γ.bindFin n).bindFin fun z => (a z.1).k)
    (fun z => ⟨z.1.1, z.2⟩) (Option.map (@some Γ.Key))
  rintro (_|_) _ <;> rfl

namespace Read

variable {α : Type} {Γ : Context α} {a : α → Layout} (h : Read Γ a)
include h

theorem point : Word Γ (fun i => vector (a i).d (1,0)) := by
  refine h.pack (fun _ => (1,0)) h.field.one ?_
  let k := fun i => (a i).k
  exact Elimination.zero_row (fun z : Σ i, Fin (k i) => (axes (a z.1).b).tests)
    (h.fieldMap.target.width.liftFin k)

theorem ones : UnitsRead Γ a (fun _ => 1) :=
  h.ambient.one.liftFin _

theorem evaluate (V : ∀ i, Fin (a i).k → (a i).Cˣ) (hv : UnitsRead Γ a V)
    (x : ∀ i, (a i).D) (hx : Word Γ (fun i => vector (a i).d (x i))) :
    Word Γ (fun i => vector (a i).b ((a i).value (V i) (x i))) := by
  let k := fun i => (a i).k
  let f := fun i j => ((V i j)⁻¹).val * ((x i).2 j).val * (V i j).val
  have z := h.fieldMap.apply (fun i => (x i).1) (h.head x hx)
  have u := (h.liftFin k).get (fun j => x j.1) (hx.liftFin k) Sigma.snd (Num.finIndex Γ k)
  have b := h.ambient.liftFin k
  have v := inverse b (fun i => V i.1 i.2) hv
  have w := h.fieldMap.target.sum h.count f (b.mul _ _ (b.mul _ _ v u) hv)
  have hw := Elimination.sub_row h.ambient.prime z (Elimination.neg_row h.ambient.prime w)
  exact hw.congr fun i => congrArg (vector (a i).b) (sub_neg_eq_add _ _)

theorem columns (V : ∀ i, Fin (a i).k → (a i).Cˣ) (hv : UnitsRead Γ a V) :
    Word Γ (fun i => BasisRAM.columns (a i).d (a i).b ((a i).value (V i))) := by
  let n := fun i => (a i).length
  apply h.space.collect
  exact (h.liftFin n).evaluate (fun i => V i.1) (hv.liftFin n) _
    ((h.space.liftFin n).entry Sigma.snd (Num.finIndex Γ n))

end Read

end Layout

end Pencil

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
