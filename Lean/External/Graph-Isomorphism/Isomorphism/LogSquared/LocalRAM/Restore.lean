module

public import Isomorphism.LogSquared.LocalRAM.Upper

@[expose] public section

/-!
# Reading the actual restoration fragment

The terminal request keeps the parent's header. The positive child
carries the ordinary tag under the recursive-call tag. Both branches
read the exact result of the mixed program with the same supply.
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

open GI.Quartic.OrdinaryRAM (visiblePacket initialVisible AuxWire Reach)
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame
universe i

variable {u l a b m : ℕ} {x : Job} {main : GI.CFSG}

variable (N : Net.{i} x main c w u l a b m)
    (h : Stair.Hard x.F x.hd c)
    (E : AuxWire N.X) (P : Projections c w) (f : Responses) (e : ℕ)

variable (z : x.OrdinaryAt l)

open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.Tasks
variable {v : Internal x.d} {H : Frame v}

abbrev childInput (H : Frame v) (ht : H.Exact) : StageInput :=
  ⟨x.d,x.hd,v,H,ht,x.j.measure⟩

abbrev ordinaryCalls : Track.Respond x.F l N.X c w u (.inl z) := (networkTree N h).program.recall (.inl z)

abbrev restoreAt (t : Track.Child z H) :=
  Track.restore (ordinaryCalls N h z) main N.reserve t x.hd a

variable (t : Track.Child z H)

theorem chosen_script (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j)) :
    ∃ s, Local.Reports (encoding N h E).wire (networkTree N h).program
      (x.supply P f e) (Zero.choose H (ordinaryCalls N h z) (Track.space main N.reserve t) x.hd a (Track.port t N.X)) s ∧
      Exit.Matches (childInput (x := x) H t.exact)
        ((Zero.choose H (ordinaryCalls N h z) (Track.space main N.reserve t) x.hd a (Track.port t N.X)).body.run (x.supply P f e)) s := by
  let S := Track.space main N.reserve t
  have hr := Local.Reports.zero (W := (encoding N h E).wire) (P := (networkTree N h).program)
    (f := x.supply P f e) (B := (networkTree N h).B)
    (x := .inl z) H S x.hd a (Track.port t N.X)
  refine ⟨_,hr,?_⟩
  unfold Exit.Matches Zero.choose
  by_cases hz : H.taskMass = 0
  · rw [dite_eq_left hz,dite_eq_left hz,ite_eq_left hz]
    let q := Zero.packet H x.hd hz S w
    exact ⟨x.supply P f e q,supply_good hf q,rfl,rfl⟩
  · rw [dite_eq_right hz,dite_eq_right hz,ite_eq_right hz]
    simp only [Wide.direct,Query.run_bind,Query.run]
    rfl

theorem restore_script (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j)) :
    ∃ s, Local.Reports (encoding N h E).wire (networkTree N h).program
      (x.supply P f e) (restoreAt N h z t) s ∧
      Exit.Matches (childInput (x := x) H t.exact)
        ((restoreAt N h z t).body.run (x.supply P f e)) s := by
  obtain ⟨s,hs,hm⟩ := chosen_script N h E P f e z t hf
  unfold restoreAt Track.restore
  refine ⟨s,?_,?_⟩
  · apply Local.Reports.price
    exact hs
  · dsimp only [Fragment.price]
    exact hm

end Job

end GI.LogSquared.Wide.Wire
end
