module

public import Isomorphism.LogSquared.FrameRAM.AdjustCoefficient

@[expose] public section

/-! # Apply the column selector to projected algebra coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Adjust
open Blocks Blocks.Motion
variable {p : α → ℕ} [∀ a, Fact (p a).Prime] {A G : α → Type} [∀ a, Ring (A a)]
    [∀ a, Group (G a)] {N : ∀ a, Subgroup (G a)} [∀ a, (N a).Normal]
    {Z : α → Type} [∀ a, AddCommGroup (Z a)] [∀ a, Module (A a) (Z a)]
    [∀ a, Module (ZMod (p a)) (Z a)]
    {U : ∀ a, Sections.Cover (A a) (ZMod (p a)) (G a) (Z a)}
    {P : ∀ a, Presentation (p a) (U a).twist (N a)}
    (R : ∀ a, ArrayChart (U a) (P a)) (j : ∀ a, Fin (P a).n)
    (g : ∀ a, (P a).localGroup (j a)) (t : ∀ a, Fin ((P a).d (j a)))

theorem select (x : ∀ a, A a)
    (hx : ∀ a, (P a).coefficient (j a) (x a) = Matrix.single (t a) (t a) 1)
    (hd : Num Γ (fun a => (P a).d (j a)))
    (test : let m := fun a => (P a).d (j a)
            Num ((Γ.bindFin m).bindFin (fun z => m z.1)) (fun z => bit
              (project (P z.1.1).chart ((U z.1.1).twist (g z.1.1).val (x z.1.1))
                (j z.1.1) z.1.2 z.2 = 0))) :
    Num Γ (fun a => (column ((R a).twisted (j a)) (t a) (g a)).val) := by
  refine index (fun a => (R a).twisted (j a)) t g hd (test.congr ?_)
  intro z
  rw [diagonal (R z.1.1) (j z.1.1) (g z.1.1) (x z.1.1) _ (hx z.1.1)]

end Adjust

end GI.LogSquared.FrameRAM
end
