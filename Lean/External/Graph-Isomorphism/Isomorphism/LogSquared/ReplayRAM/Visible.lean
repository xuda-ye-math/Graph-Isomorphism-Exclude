module

public import Isomorphism.LogSquared.ReplayRAM.Dispatch

@[expose] public section

/-! # Split on the visible cutoff and run the large traversal -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace ProgramPath

variable {A : Source} {k : ℕ} {B : ProgramPath A}

open GI.RAM.First.Image

def Large (B : ProgramPath A) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (v : α → Visit) (h : ∀ i, A.Active (v i)),
    Num Γ (fun i => scale (v i).d) → Num Γ (fun i => (v i).d) →
    Word Γ (fun i => (v i).j.payload.encode) →
    Plays Γ (fun i => ((B.steps (v i) (h i)).map (command A (v i))).map Event.code)
      (fun i => (v i).j.encodeReply ((A.plan (v i) (h i)).run (A.response (v i))))

variable {α : Type} {Γ : Formula.Context α} {v : α → Visit}

theorem active (A : Source) (hd : Num Γ (fun i => (v i).d))
    (hj : Word Γ (fun i => (v i).j.payload.encode)) :
    Num Γ (fun i => bit (A.Active (v i))) := by
  have l := Cap.fixed_power (hd.add (Num.const Γ 2)) (cutoff A.p.domains)
  have r : Num Γ (fun i => (v i).j.degree) := (readNat hj).1
  apply (l.iteLt r (Num.const Γ 1) (Num.const Γ 0)).congr
  intro i
  split
  · exact (bit_true (show A.Active (v i) from ‹_›)).symm
  · exact (bit_false (show ¬ A.Active (v i) from ‹_›)).symm

theorem visible (h : B.Large) : B.route.Visible := by
  intro α Γ v hp hd packet
  apply Plays.cases (active A hd packet)
  · let e := @Subtype.val α (fun i => A.Active (v i))
    refine (h (v ∘ e) (fun i => i.property) (hp.reindex e) (hd.reindex e)
      (packet.reindex e)).congr ?_ (fun i => (A.output _ i.property).symm)
    intro i
    simp only [Function.comp_apply,route,path,dite_eq_left i.property,e]
  let e := @Subtype.val α (fun i => ¬A.Active (v i))
  let Γ' := Γ.reindex e
  have q := (Word.bit Γ' true).append ((Word.bit Γ' false).append (packet.reindex e))
  apply (Plays.ask q (fun i => (v (e i)).j.encodeReply (A.base.answer (v (e i)).j))).congr
  · intro i
    simp only [route,path,dite_eq_right i.property,e]
    rfl
  intro i
  unfold Source.deck
  rw [A.stop _ _ (Nat.le_of_not_gt i.property)]
  rfl

end ProgramPath

end GI.LogSquared.Replay
end
