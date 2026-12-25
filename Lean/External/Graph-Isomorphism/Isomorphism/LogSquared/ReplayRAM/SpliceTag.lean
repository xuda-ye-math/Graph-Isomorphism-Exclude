module

public import Isomorphism.LogSquared.ReplayRAM.Ready
public import Isomorphism.LogSquared.StackRAM.Replay

@[expose] public section

/-! # Add fixed control bits without changing the supplied replies -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Splice

variable {α : Type} {Γ : Formula.Context α} {u : α → Bits} {l : α → Script}

def tag (m : Bits) (z : Bits × Bits) : Bits × Bits := (m ++ z.1,z.2)

theorem untag {p : Script} {m w v : Bits} {b : Bool}
    (hs : Served (p.map (tag m)) w b v) :
    ∃ r, Served p w b r ∧ v = if b then r else m ++ r := by
  induction p generalizing w with
  | nil =>
    cases hs
    exact ⟨_,.endOf _,rfl⟩
  | cons z p ih =>
    rcases z with ⟨q,r⟩
    simp only [List.map_cons,tag] at hs
    cases hs with
    | ask => exact ⟨_,.ask _ _ _,rfl⟩
    | read _ _ h =>
      obtain ⟨y,g,t⟩ := ih h
      exact ⟨_,.read _ _ g,t⟩

theorem prepend (m : Bits) (h : Plays Γ l u) :
    Plays Γ (fun i => (l i).map (tag m)) u := by
  intro β f w v b issued tape
  choose r seen eq using fun i => untag (issued i)
  have a := h f seen tape
  have g := (Word.const _ (true :: m)).append (a.drop (Num.const _ 1))
  apply (a.iteTop g a).congr
  intro i
  rw [eq i]
  cases b i <;> rfl
end Splice

end GI.LogSquared.Replay
end
