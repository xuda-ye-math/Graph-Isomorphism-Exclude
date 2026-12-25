module

public import Isomorphism.LogSquared.FrameRAM.MovesChain

@[expose] public section

/-! # Irreducibility passes from a gap to any faithful model of the quotient -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Service GI.RAM.ShortRead GI.RAM.Auxiliary.SingleExponential
open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
namespace Moves
section
variable {F V W G : Type} [Field F] [AddCommGroup V] [AddCommGroup W]
    [Module F V] [Module F W] (ρ : G → V → V) (A : G → W → W)
    {L R : Submodule F V} (le : L ≤ R) (j : W →ₗ[F] V ⧸ L)
    (inj : Function.Injective j) (ran : j.range = R.map L.mkQ)
    (law : ∀ g v x, j v = L.mkQ x → j (A g v) = L.mkQ (ρ g x))
    (atom : ∀ X : Submodule F V, (∀ g, ∀ x ∈ X, ρ g x ∈ X) →
      L ≤ X → X ≤ R → X = L ∨ X = R)
include le inj ran law atom

theorem simpleFactor (Y : Submodule F W) (hy : ∀ g, ∀ y ∈ Y, A g y ∈ Y) :
    Y = ⊥ ∨ Y = ⊤ := by
  let X := (Y.map j).comap L.mkQ
  have lx : L ≤ X := by
    intro x hx
    exact ⟨0,Y.zero_mem,(map_zero j).trans ((Submodule.Quotient.mk_eq_zero L).mpr hx).symm⟩
  have xr : X ≤ R := by
    have u : Y.map j ≤ j.range := by
      rintro _ ⟨v,_,rfl⟩
      exact ⟨v,rfl⟩
    rw [ran] at u
    have t := Submodule.comap_mono (f := L.mkQ) u
    rwa [Submodule.comap_map_eq,Submodule.ker_mkQ,sup_eq_left.mpr le] at t
  have perm (g : G) : ∀ x ∈ X, ρ g x ∈ X := by
    rintro x ⟨v,hv,e⟩
    exact ⟨A g v,hy g v hv,law g v x e⟩
  have eq : X.map L.mkQ = Y.map j := Submodule.map_comap_eq_of_surjective L.mkQ_surjective _
  have hi := Submodule.map_injective_of_injective inj
  rcases atom X perm lx xr with h|h
  · left
    apply hi
    rw [Submodule.map_bot,← eq,h]
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero L).mpr hx
  right
  apply hi
  rw [← eq,h,Submodule.map_top,ran]
end
end Moves

end Node

end GI.LogSquared.FrameRAM
end
