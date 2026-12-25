module

public import Isomorphism.LogSquared.LocalRAM.Terminal

@[expose] public section

/-!
# Choosing between a terminal call and a recursive child

The controller tests the zero-slot case before it attempts to read
a kernel row. Otherwise inclusion in the denominator is equivalent
to vanishing task mass. The two initial bits of a recursive call
select a child and then select the ordinary summand.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Wide.Wire.Exit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Layer
open GI.Quartic.Large.Linear.Engine
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {α : Type} {Γ : Context α} {x : α → StageInput}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM (visiblePacket)

def Matches (u : StageInput) (a : u.j.Reply) (s : Script) : Prop :=
  if u.F.taskMass = 0 then
    ∃ b, (request u).pureTop.Good b ∧ s = exchange u b ∧ a = response u b
  else s = [(true :: false :: (Codec.nat.put u.m ++ visiblePacket u.F),u.j.encodeReply a)]

variable (hx : GI.Quartic.Large.Linear.Engine.Given Γ (fun i => (x i).sample) .logSquared)
    (v : GI.Quartic.OrdinaryRAM.Regular.Layers.Given Γ x)

include hx v in
theorem test (hm : ∀ i, 0 < (x i).F.m) :
    Num Γ (fun i => bit ((x i).F.taskMass = 0)) := by
  have top : At Γ (fun i => (x i).sample) (fun i => (x i).F.goal (x i).hd) :=
    @Slices.ofList .logSquared α Γ (fun i => (x i).sample) hx (fun i => (x i).F.kernel)
      (fun i => (x i).F.normal) (fun i => (x i).F.generators)
      (fun i => (x i).F.generated) (v.kernel hm)
  apply (Slices.included hx top (Primitive.start hx)).congr
  intro i
  have eq : (x i).F.kernel ≤ (x i).j.cover.denominator ↔ (x i).F.taskMass = 0 :=
    ⟨fun h => (x i).F.mass_zero.mpr (le_antisymm h (x i).F.full),
      fun h => ((x i).F.mass_zero.mp h).le⟩
  exact congrArg bit (propext eq)

theorem empty_slots (u : StageInput) (h : u.F.m = 0) : u.F.taskMass = 0 := by
  by_contra hn
  obtain ⟨a,_⟩ := u.F.has_part.mp (Nat.pos_of_ne_zero hn)
  exact Nat.not_lt_zero _ (a.isLt.trans_le h.le)

include hx v in
theorem play (top : TopData Γ (fun i => (x i).F))
    (a : ∀ i, (x i).j.Reply) (s : α → Script) (ok : ∀ i, Matches (x i) (a i) (s i)) :
    Plays Γ s (fun i => (x i).j.encodeReply (a i)) := by
  have zero {β : Type} (k : β → α) (hz : ∀ i, (x (k i)).F.taskMass = 0) :
      Plays (Γ.reindex k) (fun i => s (k i)) (fun i => (x (k i)).j.encodeReply (a (k i))) := by
    have cert (i) : ∃ b, (request (x (k i))).pureTop.Good b ∧
        s (k i) = exchange (x (k i)) b ∧ a (k i) = response (x (k i)) b := by
      simpa only [Matches,ite_eq_left (hz i)] using ok (k i)
    choose b good log answer using cert
    exact (terminal (hx.reindex k) hz b good (v.measure.reindex k)).congr
      (fun i => (log i).symm) (fun i => congrArg (x (k i)).j.encodeReply (answer i).symm)
  have slots := Slices.count (x := fun i => (x i).sample) (F := fun i => (x i).F) v.frame
  apply Plays.ifTest (bit_isZero slots)
  · exact fun k h => zero k (fun i => empty_slots _ (h i))
  intro β k h
  apply Plays.ifTest (test (hx.reindex k) (v.reindex k) (fun i => Nat.pos_of_ne_zero (h i)))
  · exact fun g hz => zero (k ∘ g) hz
  intro δ g hp
  have input := (ChildTop.input v top).reindex (k ∘ g)
  refine (Plays.ask ((Word.bit _ true).append ((Word.bit _ false).append input))
    (fun i => (x (k (g i))).j.encodeReply (a (k (g i))))).congr ?_ (fun _ => rfl)
  intro i
  have eq := ok (k (g i))
  rw [Matches,ite_eq_right (hp i)] at eq
  exact eq.symm
end GI.LogSquared.Wide.Wire.Exit
end
