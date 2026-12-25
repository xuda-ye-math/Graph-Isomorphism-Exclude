module

public import Isomorphism.LogSquared.StackRAM.Format

@[expose] public section

/-!
# The root circuit from uniform local circuits

The height bound is applied once, at the initial frame. All later
dispatches see its original numerical headers.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace Job

variable {p r : ℕ} {P : Projections c w} {f : Responses}
    {y : α → Job}


universe i
open GI.Tasks
open GI.Quartic.OrdinaryRAM (Reach)

variable {u : ℕ} {A : ∀ t, TaskTree.{i} (y t) c w u}

theorem root_of_visits (main : GI.CFSG) (hy : Reads Γ y)
    (balanced : ∀ t, (A t).program.Balanced)
    (fmt : ∀ t, Format (A t)) (input : Word Γ (fun t => (fmt t).read (A t).root))
    {M : α → ℕ} (room : Num Γ M)
    {R : α → Stack.Rule} (law : Stack.Uniform Γ R)
    (nodes : ∀ t z,
      Reach (A t).program ((y t).supply P f e) (A t).root z →
      Stack.Visited (fmt t).wire (A t).program ((y t).supply P f e) (R t) (M t) z) :
    RootReplay A Γ P f e := by
  have hm : Num Γ (fun t => (y t).j.measure) :=
    (Num.const Γ 16).add hy.packet.length
  have bound := Cap.fixed_power hm HeightScale.visitExponent
  have paths := fun t => Stack.from_root (fmt t).wire (A t).program
    ((y t).supply P f e) (nodes t)
  have run := Stack.replay (R := R) law input room bound
    (fun t => (A t).count ((y t).responses P f e) main (balanced t)) paths
  exact run.congr (fun t => (fmt t).log P f e) (fun t => (fmt t).answer P f e)

end Job

end GI.LogSquared.Wide.Wire
end
