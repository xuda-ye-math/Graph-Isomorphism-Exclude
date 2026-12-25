module

public import Isomorphism.SingleExponential.Auxiliary.Components.Trial
public import Isomorphism.SingleExponential.Auxiliary.Components.View
public import Isomorphism.SingleExponential.Auxiliary.Basis.Specified
public import Isomorphism.SingleExponential.Auxiliary.Basis.Operators

@[expose] public section

/-!
# Displaying both regular actions

Construct the columns of the two multiplication actions from the
coefficient embeddings. Their image bases give the commuting
correction problem with trivial label used at a prescribed movement.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM
open GI.Auxiliary.SingleExponential.Components.Multipliers MulOpposite
open GI.Auxiliary.Projection

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}

namespace View

variable (h : View Γ q)
include h

theorem identity :
    BasisRAM.Map Γ (fun i => (q i).ambient.2) (fun i => (q i).ambient.2)
      (fun _ => LinearMap.id) := by
  have v := h.space.target
  refine ⟨v,v,v.basis.congr ?_⟩
  intro i
  exact congrArg (matrix (q i).ambient.2) (List.map_id _).symm

theorem postMap :
    BasisRAM.Map Γ (fun i => (q i).aBasis.2) (fun i => rowEndBasis (q i).ambient.2)
      (fun i => (post (q i).P.coeff).toLinearMap) := by
  let m := fun i => (q i).aBasis.1
  refine ⟨h.first.source,h.space.target.endBasis,h.first.source.collect _ _ ?_⟩
  have v := h.liftFin m
  exact v.identity.mulRight (fun _ => Function.injective_id)
    (fun z => post (q z.1).P.coeff ((q z.1).aBasis.2 z.2)) v.algebra
    (fun z => ((q z.1).aBasis.2 z.2).val) (v.first.atBasis Sigma.snd (Num.finIndex Γ m))
    (fun _ _ => rfl)

theorem preMap :
    BasisRAM.Map Γ (fun i => (q i).reversed) (fun i => rowEndBasis (q i).ambient.2)
      (fun i => (pre (q i).R.coeff).toLinearMap) := by
  let m := fun i => (q i).bBasis.1
  have t : Shown Γ (fun i => (q i).reversed) := ⟨h.algebra.prime,h.second.source.size⟩
  refine ⟨t,h.space.target.endBasis,t.collect _ _ ?_⟩
  have v := h.liftFin m
  exact v.identity.mulLeft (fun _ => Function.injective_id)
    (fun z => pre (q z.1).R.coeff ((q z.1).reversed z.2)) v.algebra
    (fun z => ((q z.1).bBasis.2 z.2).val) (v.second.atBasis Sigma.snd (Num.finIndex Γ m))
    (fun _ _ => rfl)

theorem rightRegular : Correction Γ (fun i => (q i).ambient.2) (fun i => (q i).rightBasis.2) :=
  ⟨h.space.target,BasisRAM.range (fun i => post (q i).P.coeff) h.postMap⟩

theorem leftRegular : Correction Γ (fun i => (q i).ambient.2) (fun i => (q i).leftBasis.2) :=
  ⟨h.space.target,BasisRAM.range (fun i => pre (q i).R.coeff) h.preMap⟩

theorem correct (x y : ∀ i, W i)
    (hx : Word Γ (fun i => vector (q i).ambient.2 (x i)))
    (hy : Word Γ (fun i => vector (q i).ambient.2 (y i))) :
    Word Γ (fun i => pairCode (q i).rightBasis.2 (q i).leftBasis.2
      ((q i).correct (x i) (y i))) :=
  h.rightRegular.specified (A := fun i => side (q i).P.coeff) h.leftRegular x y hx hy
    (fun _ => 1) h.space.target.endRing.one

end View
end GI.RAM.Auxiliary.SingleExponential.Components
