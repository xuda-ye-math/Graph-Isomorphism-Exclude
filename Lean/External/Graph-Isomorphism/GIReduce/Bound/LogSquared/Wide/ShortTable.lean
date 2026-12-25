module

public import GIReduce.Bound.LogSquared.Wide.SplitShort

@[expose] public section

/-!
# A short table without an image-order cutoff

Use a perfect matching of the nonempty cells, followed by the
intersection with the diagonal. Both a missing matching and an
empty row domain are handled locally. The fee covers local work
only and still needs its implementation bound.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Tables GI.Faithful.Ordinary.Table.Local
namespace SplitFrame
variable {G : Type} [Group G] {s t n : ℕ} {R : Numbered d s G} (S : Split R)

variable {S} (h : Fits S F c w u N t)

variable (x : Tables.Input G) (hd : x.rows ≤ d) (ht : x.rows ≤ t)
    (fee : ℕ) (f : Inputs F c w u)

def direct : Dialogue F c w u (Answer G) :=
  .charge fee <|
    if hp : 1 ≤ x.rows then
      match he : x.find with
      | none => .done none
      | some _ =>
        let a := x.success he
        let z := a.request R hp hd
        .ask (packet h z ht) (fun y => .done (a.recover R hp hd (decode h z ht y)))
    else .done (shrink R (some (Tables.Input.whole R)))

theorem direct_price :
    let D := direct h x hd ht fee
    D.localCost f = fee ∧ (D.requests f).length ≤ 1 ∧ Compact s (D.run f) := by
  unfold direct
  dsimp only [Query.localCost,Query.requests,Query.run]
  split
  · split
    · exact ⟨Nat.add_zero _,Nat.zero_le _,fun _ he => by contradiction⟩
    exact ⟨Nat.add_zero _,le_rfl,shrink_compact _ _⟩
  exact ⟨Nat.add_zero _,Nat.zero_le _,shrink_compact _ _⟩

theorem direct_good (ok : Checks f (direct h x hd ht fee)) :
    x.Good s ((direct h x hd ht fee).run f) := by
  revert ok
  unfold direct
  split
  · split
    · exact fun _ => x.failure_good ‹_›
    rename_i hp b he
    intro ok
    let a := x.success he
    exact a.recover_good R hp hd _ (decode_good h (a.request R hp hd) ht _
      (ok _ List.mem_cons_self))
  exact fun _ => x.empty_good R ‹_›

end SplitFrame
end GI.LogSquared.Wide
end
