module

public import Isomorphism.LogSquared.LocalRAM.Players
public import Isomorphism.LogSquared.StairRAM.Back

@[expose] public section

/-!
# A zero-mass frame stops at the bottom slice

The equality of subgroups suffices. The two lists presenting them
need not be equal, and the outgoing request uses the bottom list.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Wide.Wire.Exit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Layer
open GI.Quartic.Large.Linear.Engine
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {α : Type} {Γ : Context α} {x : α → StageInput}

abbrev path (u : StageInput) := Stair.route u.F u.hd
abbrev request (u : StageInput) := Stair.question u.F u.hd

private theorem halt {d cap : ℕ} {J : TopBase d} (T B : Slice J)
    (h : B.group ≤ T.group) (he : T.group ≤ B.group) :
    Stairs.build cap T B h = .done B (le_antisymm h he) := by
  rw [Stairs.build,dite_eq_left he]

theorem stopped (u : StageInput) (hz : u.F.taskMass = 0) :
    path u = .done _ (u.F.mass_zero.mp hz).symm := by
  have he : (u.F.goal u.hd).group ≤ (Slice.start u.sample.t.J).group :=
    (u.F.mass_zero.mp hz).le
  exact halt (u.F.goal u.hd) (Slice.start u.sample.t.J) u.F.full he

theorem no_move (u : StageInput) (hz : u.F.taskMass = 0) (z : u.sample.t.Pairs) :
    u.sample.t.carry (path u) z = z := by
  rw [stopped u hz]
  rfl

variable (hx : Given Γ (fun i => (x i).sample) .logSquared)
    (hz : ∀ i, (x i).F.taskMass = 0)

include hx hz

theorem endpoint : At Γ (fun i => (x i).sample) (fun i => (path (x i)).last) := by
  have eq (i) : (path (x i)).last = Slice.start (x i).sample.t.J := by
    rw [stopped _ (hz i)]
    rfl
  rw [funext eq]
  exact Primitive.start hx

theorem question (hm : Num Γ (fun i => (x i).m)) :
    Word Γ (fun i => ShortRead.Second.question (x i).m (request (x i)).pureTop) := by
  have t := ShortRead.parseExact (p := fun i => (x i).sample.t.packet) hx.single
  have w := QuarticProjection.Inflation.segment_word (t := fun i => (x i).sample.t)
    (fun i => (path (x i)).last) (fun i => (path (x i)).ascending) t (endpoint hx hz)
  exact hm.put.append (Slices.pureTop (t := fun i => request (x i)) w)

end GI.LogSquared.Wide.Wire.Exit
end
