module

public import Isomorphism.LogSquared.FrameRAM.PassiveReturn
public import GIReduce.LogSquared.Positions.TreeDualImageDomain

@[expose] public section

/-! # Extend the trimmed factors on their original disjoint permutation domain -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open DualAxis
namespace PassiveLayout
variable {p r : ℕ} {O Z P : Type} [Group P] {B : O → PassiveFactor p r}
    (D : PassiveData P Z B)

def allLabels (B : O → PassiveFactor p r) :
    (∀ i : Supported B, (B i.val).G) ≃* (∀ o, (B o).G) :=
  (MulEquiv.ofBijective (omitZero B) ⟨omitZero_injective B,omitZero_onto B⟩).symm

def expand (B : O → PassiveFactor p r) (Z : Type) :
    Full (fun i : Supported B => (B i.val).G) Z ≃* Full (fun o => (B o).G) Z :=
  (allLabels B).prodCongr (MulEquiv.refl _)

theorem expand_order (x : P) :
    expand B Z (terminalMap D x) = (fun o => D.factor o x,D.base x) := by
  apply Prod.ext
  · exact (MulEquiv.ofBijective (omitZero B)
      ⟨omitZero_injective B,omitZero_onto B⟩).symm_apply_apply (MonoidHom.pi D.factor x)
  · rfl

def block (B : O → PassiveFactor p r) (Z : Type) :=
  (onPoints (fun o => (B o).G) Z).toPerm.comp (expand B Z).toMonoidHom

theorem block_injective : Function.Injective (block B Z) :=
  (Passive.detects _ _).comp (expand B Z).injective

variable [Fintype Z] [Fintype O] [∀ o, Fintype (B o).G]

theorem block_order (x : P) : block B Z (terminalMap D x) = (passiveDomain D).ρ.toPerm x := by
  change (onPoints (fun o => (B o).G) Z).toPerm (expand B Z (terminalMap D x)) = _
  rw [expand_order]
  let f : P →* Full (fun o => (B o).G) Z := (MonoidHom.pi D.factor).prod D.base
  change (onPoints _ Z).toPerm (f x) = ((onPoints _ Z).comap f).toPerm x
  ext i
  rw [RightAction.toPerm_apply,RightAction.toPerm_apply,RightAction.comap_act,map_inv]

end PassiveLayout

end GI.LogSquared.FrameRAM
end
