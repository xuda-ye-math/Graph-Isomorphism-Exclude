module

public import GIReduce.Auxiliary.SingleExponential.Components.Ideals.Bridge
public import Isomorphism.SingleExponential.Auxiliary.Basis.Operators
public import Isomorphism.SingleExponential.Auxiliary.Basis.Fiber
public import Isomorphism.SingleExponential.Auxiliary.Basis.Adjust

@[expose] public section

/-!
# Realizing the projector and the intertwining unit

Display the action of each ideal basis vector and solve for the
identity matrix in those coordinates. Two partial-inverse traversals
then give a comparing unit in the simple algebra itself.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.IdealRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open First.Quartic.Inflation Affine.Mixed BasisRAM GI.Auxiliary.SingleExponential.Components.Ideals

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}

variable (v : Nonunit.Visible Γ b) (d : Hand)
include v

section

variable {m : α → ℕ} (I : ∀ i, Submodule (ZMod (p i)) (A i))
    (s : ∀ i, stable d (I i)) {a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (I i)}
    (u : BasisRAM.Map Γ a b (fun i => (I i).subtype))

include u

theorem operators :
    BasisRAM.Map Γ a (fun i => rowEndBasis (a i)) (fun i => operator d (I i) (s i)) := by
  refine ⟨u.source,u.source.endBasis,u.source.collect _ (fun i => operator d (I i) (s i)) ?_⟩
  have h := u.liftFin m
  have t := h.atBasis Sigma.snd (Num.finIndex Γ m)
  cases d
  · exact h.mulLeft (fun _ => Subtype.val_injective)
      (fun z => operator .right (I z.1) (s z.1) (a z.1 z.2)) (v.liftFin m) _ t
      (fun _ _ => rfl)
  · exact h.mulRight (fun _ => Subtype.val_injective)
      (fun z => operator .left (I z.1) (s z.1) (a z.1 z.2)) (v.liftFin m) _ t
      (fun _ _ => rfl)

theorem projector : Word Γ (fun i => vector (b i) (projection d (I i) (s i) (a i)).val) :=
  u.apply _ ((operators v d I s u).preimage (fun _ => 1) u.source.endRing.one)

end

open GI.RAM.Quartic.Aligned.Common

theorem unit [∀ i, Finite (A i)] [∀ i, IsSimpleRing (A i)] [∀ i, IsSemisimpleRing (A i)]
    (e f : ∀ i, A i) (he : ∀ i, IsIdempotentElem (e i)) (hf : ∀ i, IsIdempotentElem (f i))
    (h : ∀ i, finrank (ZMod (p i)) (fixed (ZMod (p i)) d (e i)) =
      finrank (ZMod (p i)) (fixed (ZMod (p i)) d (f i)))
    (x : Word Γ (fun i => vector (b i) (e i))) (y : Word Γ (fun i => vector (b i) (f i))) :
    Word Γ (fun i => vector (b i) (bridge (b i) d (he i) (hf i) (h i)).val) := by
  have t := UnitRAM.stage_ready v
  obtain ⟨u,_⟩ := Fields.split (t.iterate e f x y)
  have s := t.sub (fun _ => 1) e v.one x
  have r := t.sub (fun _ => 1) f v.one y
  obtain ⟨w,_⟩ := Fields.split (t.iterate (fun i => 1-e i) (fun i => 1-f i) s r)
  exact t.add _ _ u w

end GI.RAM.Auxiliary.SingleExponential.Components.IdealRAM
