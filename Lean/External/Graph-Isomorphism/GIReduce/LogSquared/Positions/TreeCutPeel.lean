module

public import GIReduce.LogSquared.Positions.TreeCutListed

@[expose] public section

/-!
# Selecting one coordinate or solving by translations along a normal chain
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.Service GI.Vector.Affine GI.Vector.Affine.Search
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (x : Job N)
    (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
    (A : Node N.G (Fintype.card P))

def peel (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
    (l : List (Probe N.G)) (silent : Silent N.action x.f (jointNode N l).group) :
    x.Reply := by
  induction l with
  | nil =>
    exact False.elim (x.proper (topNode N) hn silent rfl)
  | cons u l ih =>
    let A := kernelNode N u
    let B := jointNode N l
    have he : Silent N.action x.f (A.group ⊓ B.group) := by
      unfold A
      rw [kernel_group]
      exact silent
    by_cases t : N.linearTest A.gens
    · have h := (N.linearTest_iff _).mp t
      rw [A.generated] at h
      cases translatedOrSilent x hs A h with
      | inl r => exact r
      | inr h => exact coordinateReply x u h.down
    · have h : ¬ Kills N.action A.group :=
        fun e => t ((N.linearTest_iff _).mpr (by rwa [A.generated]))
      have hb := (detects (dataOf x) hs hn A.group B.group he).resolve_left h
      cases translatedOrSilent x hs B hb with
      | inl r => exact r
      | inr h => exact ih h.down

def nonprincipal (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
    (l : List (Probe N.G)) (solvable : Group.IsSolvable (joint l)) : x.Reply := by
  let A := jointNode N l
  cases e : x.visible A with
  | none => exact peel x hs hn l (x.silent A hs hn e)
  | some g =>
    have h : ¬ Silent N.action x.f A.group := by
      intro hz
      have ht := x.visible_some A e
      exact ht.2 (hz.2 g ht.1)
    have ha : Group.IsSolvable A.group := by
      unfold A
      rwa [joint_group]
    have bound := card_le_degree_pow N.π N.faithful
    rw [← pow_two,show Nat.card P = Fintype.card P from Nat.card_eq_fintype_card] at bound
    exact fromSolvable x hs hn _ A ha (A.group.card_le_card_group.trans bound) h

end Cut

end Mixed
end GI.LogSquared.Positions
end

