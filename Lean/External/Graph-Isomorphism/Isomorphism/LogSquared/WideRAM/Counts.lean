module

public import Isomorphism.LogSquared.WideRAM.Common
public import Isomorphism.LogSquared.StairRAM.Endpoint
public import Isomorphism.First.Quartic.Ordinary.Order.Frame
public import Isomorphism.First.Quartic.Ordinary.Slices.Basic

@[expose] public section

/-! # Mean and quotient logarithms read from the displayed kernel -/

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


open GI.Quartic.Large.Linear.Engine
def sample (x : Job) : Sample := ⟨x.d,x.hd,x.j⟩

namespace Reads

variable {y : α → Job} (h : Reads Γ y)
include h

theorem scan : Given Γ (fun i => (y i).sample) .logSquared :=
  Scan.given _ h.degree h.packet h.scale

theorem goal : At Γ (fun i => (y i).sample) (fun i => (y i).F.goal (y i).hd) :=
  @Slices.ofList .logSquared α Γ (fun i => (y i).sample) h.scan
    (fun i => (y i).F.kernel) (fun i => (y i).F.normal) (fun i => (y i).F.generators)
    (fun i => (y i).F.generated) h.gen

theorem mean : Num Γ (fun i => (y i).F.meanCount (y i).hd) :=
  Order.meanCount h.scan (fun i => (y i).F) h.goal
    (Visible.slots (o := fun i => (y i).F.owner) h.key)

theorem quotient : Num Γ (fun i => (y i).F.topCount (y i).hd) :=
  Order.topCount h.scan (fun i => (y i).F) h.goal

theorem pure : Num Γ (fun i => bit (Origin.pureTest (y i).F = true)) :=
  pure_num (j := fun i => (y i).j) (fun i => (y i).F) h.scan.n h.gen h.scan.relations

end Reads


end Job

end GI.LogSquared.Wide.Wire
end
