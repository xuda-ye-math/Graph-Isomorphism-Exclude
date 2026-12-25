module

public import Isomorphism.LogSquared.WideRAM.Replay

@[expose] public section

/-! # Specialize a traversal of displayed frames to the whole pass -/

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


variable (A : Family c w) (P : Projections c w) (f : Responses) (e : ℕ)

def Traversable : Prop :=
  ∀ {β : Type} {Δ : Context β} (y : β → Job), Reads Δ y →
    Replay Δ y P f e (fun i => (y i).script A)

theorem readFull (y : α → WholeJob)
    (hp : Num Γ (fun i => (Scales.mk (y i).d).P)) (hd : Num Γ (fun i => (y i).d))
    (hw : Word Γ (fun i => (y i).j.payload.encode)) : Reads Γ (full ∘ y) := by
  obtain ⟨hn,gen,_⟩ := cover_data (j := fun t => (y t).j) hw
  have key := Visible.writeKey (o := fun t => (whole (y t).j).owner)
    hn (Num.const Γ 1) (Num.const _ 0)
  refine ⟨hp,hd,hw,key,gen,Num.const Γ 0,?_⟩
  exact Atom.Probe.mapTables (l := fun t => (y t).j.cover.generators)
    (fun t g => (whole (y t).j).top g)
    (gen.count.congr fun _ => List.length_map _) (First.Scan.Table.identity (Num.const _ 0))

theorem outer (h : Traversable A P f e) : WholeJob.Visible A P f e := by
  apply WholeJob.ready
  intro β Δ y hp hd hw
  exact h (full ∘ y) (readFull y hp hd hw)


end Job

end GI.LogSquared.Wide.Wire
end
