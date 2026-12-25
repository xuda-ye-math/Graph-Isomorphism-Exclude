module

public import GIReduce.Auxiliary.SingleExponential.Components.Layer
public import Isomorphism.SingleExponential.Auxiliary.Components.Labels
public import Isomorphism.SingleExponential.Auxiliary.Basis.Fiber

@[expose] public section

/-!
# Displaying a simple corner

The idempotent computes its own projection on every input. Reduce
these images to obtain the inclusion matrix and solve in that basis
to display the quotient algebra, including its local identity.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

section

variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]

structure DisplayedCorner (Γ : Context α)
    (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)) (v : ∀ i, Label (A i)) : Prop where
  inclusion : BasisRAM.Map Γ (fun i => (cornerBasis (b i) (v i)).2) b
    (fun i => inject (ZMod (p i)) (v i))
  projection : BasisRAM.Map Γ b (fun i => (cornerBasis (b i) (v i)).2)
    (fun i => (project (ZMod (p i)) (v i)).toLinearMap)
  algebra : Nonunit.Visible Γ (fun i => (cornerBasis (b i) (v i)).2)

theorem displayCorner {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    (h : Nonunit.Visible Γ b) (v : ∀ i, Label (A i))
    (hv : Word Γ (fun i => vector (b i) (v i).val)) :
    DisplayedCorner Γ b v := by
  let d := fun i => (cornerBasis (b i) (v i)).2
  let e := fun i => inject (ZMod (p i)) (v i)
  let f := fun i => project (ZMod (p i)) (v i)
  let t := fun i => LinearMap.mulRight (ZMod (p i)) (v i).val
  have s : Shown Γ b := ⟨h.prime,h.size⟩
  have m : BasisRAM.Map Γ b b t := by
    refine ⟨s,s,s.collect b (fun i => t i) ?_⟩
    exact (h.liftFin n).mul _ _ ((s.liftFin n).entry Sigma.snd (Num.finIndex Γ n))
      (hv.liftFin n)
  have k := image t _ (fun i => (inject_range (ZMod (p i)) (v i)).symm) m
  have a : BasisRAM.Map Γ d b e := by
    refine ⟨⟨s.prime,k.source.size⟩,s,k.images.congr ?_⟩
    intro i
    rw [columns_eq,columns_eq]
    exact congrArg (matrix (b i)) (List.map_congr_left fun j _ =>
      (cornerBasis_apply (b i) (v i) j).symm)
  have r : BasisRAM.Map Γ b d (fun i => (f i).toLinearMap) := by
    refine ⟨s,a.source,s.collect d (fun i => f i) ?_⟩
    exact (a.liftFin n).back (fun z => inject_injective _ _) _
      ((m.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n))
  exact ⟨a,r,BasisRAM.Map.quotient f (fun i => project_surjective _ _) r h⟩

end

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}

namespace Marked

variable {z : ∀ i, (q i).Address} (u : Marked Γ q z) (h : View Γ q)
include u h

theorem leftCorner :
    DisplayedCorner Γ (fun i => (q i).bBasis.2) (fun i => (z i).1) :=
  displayCorner h.secondRing _ (h.second.back (fun _ => Subtype.val_injective) _ u.left)

theorem rightCorner :
    DisplayedCorner Γ (fun i => (q i).aBasis.2) (fun i => (z i).2) :=
  displayCorner h.firstRing _ (h.first.back (fun _ => Subtype.val_injective) _ u.right)

end Marked
end GI.RAM.Auxiliary.SingleExponential.Components
