module

public import Isomorphism.LogSquared.ModuleRAM.Split
public import GIMachine.Quartic.Affine.Change.Returned

@[expose] public section

/-! # Lifting a simple submodule along the inclusion of an invariant space -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.ModuleTest

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open scoped _root_.Classical

variable {G V K : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]

def Minimal (ρ : LinearRight K G V) (U : Submodule K V) : Prop :=
  U ≠ ⊥ ∧ (∀ g, U.map (ρ.act g) ≤ U) ∧
  ∀ W : Submodule K V, W ≤ U → (∀ g, W.map (ρ.act g) ≤ W) → W = ⊥ ∨ W = U

theorem lift_minimal (ρ : LinearRight K G V) {U : Submodule K V} (h : ρ.Stable U)
    (D : Submodule K U) (s : Minimal (ρ.subaction U h) D) :
    Minimal ρ (D.map U.subtype) := by
  refine ⟨?_,?_,?_⟩
  · intro e
    apply s.1
    apply Submodule.map_injective_of_injective U.subtype_injective
    rw [Submodule.map_bot,e]
  · intro g x hx
    obtain ⟨_,⟨v,hv,rfl⟩,rfl⟩ := hx
    exact ⟨_,s.2.1 g ⟨v,hv,rfl⟩,rfl⟩
  intro W le hs
  have hw : W.comap U.subtype ≤ D := by
    intro v hv
    obtain ⟨x,hx,he⟩ := le (show U.subtype v ∈ W from hv)
    exact U.subtype_injective he ▸ hx
  have stable : ∀ g, (W.comap U.subtype).map ((ρ.subaction U h).act g) ≤
      W.comap U.subtype := by
    rintro g _ ⟨x,hx,rfl⟩
    exact hs g ⟨x.val,hx,rfl⟩
  have he : (W.comap U.subtype).map U.subtype = W := by
    rw [Submodule.map_comap_eq,← Submodule.map_top, inf_eq_right.mpr]
    exact le.trans (Submodule.map_mono le_top)
  rcases s.2.2 _ hw stable with b|t
  · rw [b,Submodule.map_bot] at he
    exact Or.inl he.symm
  rw [t] at he
  exact Or.inr he.symm

namespace Action

variable (x : Action)

/-- The rows are displayed in the original coordinates, including when
several successive restrictions were needed to find the submodule. -/
def Found (w : Bits) : Prop :=
  ∃ rs : List x.V, w = Elimination.rows x.coords.tests rs ∧
    rs.length ≤ x.frame.width ∧ Minimal x.linear (rowSpan (ZMod x.p) rs)

def basis := Elimination.rows x.coords.tests x.coords.gens

theorem whole (p : 0 < x.frame.dimension) (s : x.linear.Simple) :
    x.Found x.basis := by
  have : Nontrivial x.V := x.frame.dimension_pos_iff.mp p
  refine ⟨x.coords.gens,rfl,le_max_left _ _,?_⟩
  rw [x.coords.spans]
  exact ⟨top_ne_bot,fun _ => le_top,fun W _ h => s W h⟩

end Action

end GI.LogSquared.ModuleTest
end
