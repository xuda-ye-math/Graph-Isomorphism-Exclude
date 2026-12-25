module

public import GIReduce.Query.Substitute
public import GIMachine.Driver.Run
public import Isomorphism.LogSquared.Feedback.Turn

@[expose] public section

/-! # Agreement on reached calls fixes the whole adaptive trace -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

theorem stable {ι Y : Type} {R : ι → Type} {f g : ∀ i, R i} (p : Query R Y)
    (h : ∀ i ∈ p.requests f, f i = g i) :
    p.run f = p.run g ∧ p.requests f = p.requests g := by
  induction p with
  | done => exact ⟨rfl,rfl⟩
  | charge _ _ ih => exact ih h
  | ask i k ih =>
    have h₀ := h i (List.mem_cons_self ..)
    obtain ⟨u,v⟩ := ih (f i) (fun j hj => h j (List.mem_cons_of_mem i hj))
    simp only [Query.run,Query.requests,← h₀,u,v,and_self]

end GI.LogSquared.Replay
end
