module

public import Isomorphism.SingleExponential.Auxiliary.Components.Ideals.Display
public import Isomorphism.SingleExponential.Auxiliary.Components.Endpoints
public import GIReduce.Auxiliary.SingleExponential.Components.Ideals.Build
public import GIReduce.Auxiliary.SingleExponential.Components.Ideals.Preserve

@[expose] public section

/-!
# Physical matched ideals

Two displayed inclusions and an algebra transport determine the
comparison unit. The source inclusion also determines the preserving
algebra by one multiplication and a linear preimage.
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
    {I : ∀ i, Submodule (ZMod (p i)) (A i)}
    (u : Subbasis Γ b I) (s : ∀ i, stable d (I i))

include v u

theorem testMap :
    BasisRAM.Map Γ b b (fun i => action (ZMod (p i)) d.other
      (projection d (I i) (s i) (standardBasis (b i) (I i)).2).val) := by
  refine ⟨u.target,u.target,u.target.collect _ _ ?_⟩
  have x := (u.target.liftFin n).entry Sigma.snd (Num.finIndex Γ n)
  have y := (projector v d I s u).liftFin n
  cases d
  · exact (v.liftFin n).mul _ _ x y
  · exact (v.liftFin n).mul _ _ y x

variable [∀ i, Finite (A i)] [∀ i, IsSemisimpleRing (A i)]

include s in
theorem preserving :
    Subbasis Γ b (fun i => (preserve d (I i)).toSubmodule) :=
  matching (testMap v d u s) u _ (fun i => GI.Auxiliary.SingleExponential.Components.Ideals.preserving d (I i) (s i) _)

variable [∀ i, IsSimpleRing (A i)] {m : α → ℕ}
    {B : α → Type} [∀ i, Ring (B i)] [∀ i, Algebra (ZMod (p i)) (B i)]
    [∀ i, Finite (B i)] [∀ i, IsSemisimpleRing (B i)]
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (B i)}
    (w : Nonunit.Visible Γ c) {J : ∀ i, Submodule (ZMod (p i)) (B i)}
    (a : Subbasis Γ c J) (t : ∀ i, stable d (J i))

include w a in
theorem move (σ : ∀ i, B i ≃ₐ[ZMod (p i)] A i)
    (h : BasisRAM.Map Γ c b (fun i => (σ i).toLinearMap))
    (r : ∀ i, finrank (ZMod (p i)) (J i) = finrank (ZMod (p i)) (I i)) :
    Word Γ (fun i => vector (b i) (transport (b i) d (σ i) (I i) (J i) (s i) (t i)
      (standardBasis (b i) _).2 (standardBasis (c i) _).2 (r i)).val) :=
  unit v d _ _ (fun i => transported_idem d (σ i) _ (t i) _)
    (fun i => projection_idem d _ (s i) _)
    (fun i => transported_rank d (σ i) _ _ (s i) (t i) _ _ (r i))
    (h.apply _ (projector w d J t a)) (projector v d I s u)

end GI.RAM.Auxiliary.SingleExponential.Components.IdealRAM
