module

public import GIMachine.First.Affine.Refine.Packet

@[expose] public section

/-!
# The two searches in a bounded interval

Concatenating the seeds and the enumerated representatives preserves
the first successful candidate. Failure of both searches means the
interval is chief, so its packet remains unchanged.
-/

noncomputable section

namespace GI.RAM.First.Affine.Refine.Span

open GI.Tables GI.Tables.Fixed

variable {d k : ℕ} {x : ImageTask d k} (S : Span x)

def candidates := S.top.seeds ++ (S.bot.enumerate S.top S.lt.le).reps

def selected (i : ℕ) (M : Node x) :=
  if i < Nat.card M.group then node S.bot ++ node M else node M ++ node S.top

def reply (i : ℕ) : Option x.P → Bits
  | none => S.wire
  | some g => S.selected i (S.bot.grow g)

theorem small : S.bot.width S.top ≤ SplitWork.threshold x :=
  (S.bot.width_le_card S.top S.lt.le).trans S.cap

theorem grow_small {g : x.P} (hg : S.bot.find S.top S.candidates = some g) :
    Nat.card (S.bot.grow g).group ≤ SplitWork.threshold x :=
  (Subgroup.card_le_of_le (S.bot.grow_le S.lt.le (S.bot.found S.top hg).1)).trans S.cap

theorem wire_branch (i : ℕ) (M : Node x) (lo : S.bot.group < M.group)
    (hi : M.group < S.top.group) :
    (S.branch i (.split M lo hi)).wire = S.selected i M := by
  rw [branch, selected]
  split <;> rfl

theorem answer (I : Search d k) (r : Rates) (i : ℕ) :
    (S.step (I.splitter r) i).wire = S.reply i (S.bot.find S.top S.candidates) := by
  have e : S.bot.find S.top S.candidates =
      (S.bot.find S.top S.top.seeds).or
        (S.bot.find S.top (S.bot.enumerate S.top S.lt.le).reps) := List.find?_append
  rw [e, step]
  change (S.branch i (I.run r x S.bot S.top S.lt).1).wire = _
  unfold Search.run
  dsimp only
  split
  · rename_i g hg
    conv_rhs => rw [hg]
    exact S.wire_branch i _ _ _
  · rename_i hm
    conv_rhs => rw [hm]
    rw [dite_eq_left S.small]
    unfold Node.exhaustive Node.decideBy
    dsimp only
    split
    · rename_i hn
      conv_rhs => rw [hn]
      rfl
    · rename_i g hg
      conv_rhs => rw [hg]
      exact S.wire_branch i _ _ _

end GI.RAM.First.Affine.Refine.Span
