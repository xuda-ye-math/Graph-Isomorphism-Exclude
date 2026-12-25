module

public import Isomorphism.LogSquared.ModelRAM.Represent

@[expose] public section

/-! # Installing the two linear presentations without an oracle -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open Matrix
open scoped MatrixGroups

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

def gl (b : Format) (e : Fin k ≃ I) : Presentation :=
  ⟨GL I b.K,inferInstance,inferInstance,ambient b.table e⟩

def sl (b : Format) (k : ℕ) : Presentation :=
  ⟨SL(k,b.K),inferInstance,inferInstance,special b.table k⟩

def generalMap (b : Format) (e : Fin k ≃ I) : RepresentationOf b k (gl b e) where
  matrix := ((Matrix.reindexAlgEquiv b.K b.K e).symm.toMonoidHom).comp
    (Units.coeHom (Matrix I I b.K))
  inj := unlabel_injective e

def specialMap (b : Format) (k : ℕ) : RepresentationOf b k (sl b k) where
  matrix := Matrix.SpecialLinearGroup.coeMonoidHom
  inj := fun _ _ h => Subtype.ext h

variable {u : α → Format} {m : α → ℕ}

theorem Space.generalTable (s : Space Γ u m) (pos : ∀ i, 0 < m i)
    {J : α → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (e : ∀ i, Fin (m i) ≃ J i) :
    CoordinateTable Γ u m (fun i => gl (u i) (e i)) (fun i => generalMap (u i) (e i)) :=
  ⟨s,s.general pos e⟩

theorem Space.specialTable (s : Space Γ u m) (pos : ∀ i, 0 < m i) :
    CoordinateTable Γ u m (fun i => sl (u i) (m i)) (fun i => specialMap (u i) (m i)) :=
  ⟨s,s.linear pos⟩

end GI.LogSquared.Wide.Wire.ModelPlay
end
