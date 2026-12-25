module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.TopService.Promote
public import Isomorphism.First.Alternative.Short.Second.Visible

@[expose] public section

/-!
# Bytewise simulation of a promoted short program

Changing the proof of admissibility leaves the numbered question
unchanged. Choose one answer function on the old frame and use it
throughout the program. Equality holds for the full ordered script
and not just for the number of requests.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Promoted

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Raised.TopService GI.Bound

variable {d e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {c q : Rules} {α : Type}

def message (header : Bits) (f : R.ShortAnswers c) (z : R.Request c) :=
  (header ++ z.val.encode,z.val.wireReply (f z))

variable (scope : R.Raised F p e) (permit : RulesWithin j (budget q p e) c)
    (f : R.ShortAnswers c) (header : Bits)

theorem simulation (A : F.ShortProgram q α) (ht : Confined A) :
    ∃ g : F.ShortAnswers q,
      (promote scope permit A ht).run f = A.run g ∧
      ((promote scope permit A ht).requests f).map (message header f) =
        (A.requests g).map (message header g) ∧
      (ValidShort f (promote scope permit A ht) → ValidShort g A) := by
  obtain ⟨g,hg⟩ := answers scope permit f
  refine ⟨g,?_⟩
  induction A with
  | done => exact ⟨rfl,rfl,fun _ _ h => False.elim (List.not_mem_nil h)⟩
  | charge _ _ ih => exact ih ht
  | ask z k ih =>
    let y := send scope permit z ht.1
    obtain ⟨hr,hw,hv⟩ := ih (f y) (ht.2 (f y))
    simp only [promote,Query.run,Query.requests,ValidShort,List.map_cons,hg z ht.1]
    refine ⟨hr,congrArg₂ List.cons ?_ hw,?_⟩
    · unfold message
      rw [hg z ht.1]
      rfl
    intro hf a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [hg _ ht.1]
      exact hf y List.mem_cons_self
    exact hv (fun a h => hf a (List.mem_cons_of_mem _ h)) a ha

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Promoted

