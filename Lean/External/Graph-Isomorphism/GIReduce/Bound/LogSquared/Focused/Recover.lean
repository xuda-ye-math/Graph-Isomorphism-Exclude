module

public import GIReduce.Bound.LogSquared.Focused.Table

@[expose] public section

/-!
# Reconstructing a compatible table from its entry answers

Both marked turns and the final comparison use the same reconstruction.
The test applies to clipped lists even if an earlier reply was invalid.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Focused
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Linked
variable {G Q B : Type} [Group G] [Group Q] {s m n k a l W work calls fee : ℕ}
    {R : Numbered d s G} {t : Linked.Input d m s k n G Q}

variable (P : TablesAt F c w u N work calls)
    (H : Capacity F c w u N a B)
    (hn : W^42 ≤ N)

namespace Recover
open GI.Faithful.Linked.Input
variable (D : MovingRows.Fit t.numbered a B) (hw : t.width ≤ W)
    (M : Fin k → Fin k → Answer G)

include hn hw in
theorem size (he : t.passes M = true) : (t.table M he).measure t.numbered ≤ N :=
  (t.packet_size M he).trans ((Nat.pow_le_pow_left hw _).trans
    ((Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le (t.large.trans hw))
      (by decide : 14 ≤ 42)).trans hn))

def task (he : t.passes M = true) :=
  P D.split (t.table M he) (size hn hw M he) (H.fits D _ (size hn hw M he))

variable (fee : ℕ) (f : Inputs F c w u)

def send : Dialogue F c w u (Answer G) :=
  .charge fee <|
    if he : t.passes (clipped M m) = true then
      (task P H hn D hw _ he).body.bind (fun z => .done (t.restore (clipped M m) z))
    else .done none

theorem short : Tables.Compact m ((send P H hn D hw M fee).run f) := by
  simp only [send,Query.run]
  split
  · rw [Query.run_bind,Query.run]
    exact t.restore_compact _ _
  exact fun _ he => by contradiction

theorem correct (hi : t.S.Independent) (hg : t.GoodEntries M) (hs : ShortRows M m)
    (ok : Checks f (send P H hn D hw M fee)) :
    values ((send P H hn D hw M fee).run f) = t.solutions := by
  have hg' : t.GoodEntries (clipped M m) := (clipped_eq M hs).symm ▸ hg
  have he := t.passes_of_good _ hg'
  simp only [Checks,send,dite_eq_left he,Query.requests,Query.requests_bind,List.append_nil] at ok
  simp only [send,dite_eq_left he,Query.run,Query.run_bind]
  exact t.restore_exact _ hi hg' he _ ((task P H hn D hw _ he).exact f ok)

theorem priced :
    let L := send P H hn D hw M fee
    L.localCost f ≤ fee+work ∧ (L.requests f).length ≤ calls := by
  unfold send
  split
  · rename_i he
    simp only [Query.localCost,Query.localCost_bind,Nat.add_zero,Query.requests,
      Query.requests_bind,List.append_nil]
    have hp := (task P H hn D hw _ he).priced f
    exact ⟨Nat.add_le_add_left hp.1 _,hp.2⟩
  exact ⟨Nat.add_le_add_left (Nat.zero_le _) _,Nat.zero_le _⟩

end Recover
end GI.LogSquared.Wide.Focused
end
