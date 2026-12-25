module

public import GIReduce.Bound.LogSquared.Focused.Table

@[expose] public section

/-!
# A marked entry over the original frame

For an expanded table of width W the auxiliary matching problem
has width at most W cubed. Its encoded table has size at most
W to the power 42. There is no recursive size substitution here.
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

namespace Probe
variable {i : Fin k} (D : t.Probe i a B) (hw : t.width ≤ W) [DecidableEq G] (z : G)

omit [DecidableEq G] in
include hn hw in
theorem size : (D.problem z).table.measure (D.problem z).numbered ≤ N := by
  have hg := (D.width z).trans (Nat.pow_le_pow_left hw _)
  apply (D.problem z).table_size.trans
  apply (Nat.pow_le_pow_left hg _).trans
  rw [← pow_mul]
  exact hn

def task := P (D.fit z).split (D.problem z).table (size hn D hw z)
  (H.fits (D.fit z) _ (size hn D hw z))

variable (v : Fin k) (fee : ℕ) (f : Inputs F c w u)

def send : Dialogue F c w u (Answer G) :=
  .charge fee <|
    match t.transporter i v with
    | none => .done none
    | some y =>
      ((task P H hn D hw y.rep).body).bind fun b =>
        .done (t.translate i y.rep ((D.problem y.rep).restore b))

theorem short : Tables.Compact m ((send P H hn D hw v fee).run f) := by
  simp only [send,Query.run]
  split
  · exact fun _ he => by contradiction
  rename_i y _
  rw [Query.run_bind,Query.run]
  exact t.translate_short _ _ (fun _ h => (D.problem y.rep).restore_length _ h)

theorem correct (ok : Checks f (send P H hn D hw v fee)) :
    values ((send P H hn D hw v fee).run f) = t.cell i v := by
  revert ok
  unfold send
  split
  · exact fun _ => (t.missing i v ‹_›).symm
  rename_i y hy
  simp only [Checks,Query.requests,Query.requests_bind,List.append_nil,Query.run,Query.run_bind]
  intro ok
  apply t.translate_exact _ _ _ (t.moves _ _ hy)
  intro g
  exact ((D.problem y.rep).restore_exact _ ((task P H hn D hw y.rep).exact f ok)
    (D.uniform _) g).trans (and_iff_right (D.whole y.rep g))

theorem priced :
    let L := send P H hn D hw v fee
    L.localCost f ≤ fee+work ∧ (L.requests f).length ≤ calls := by
  unfold send
  split
  · exact ⟨Nat.add_le_add_left (Nat.zero_le _) _,Nat.zero_le _⟩
  rename_i y _
  simp only [Query.localCost,Query.localCost_bind,Nat.add_zero,Query.requests,
    Query.requests_bind,List.append_nil]
  have hp := (task P H hn D hw y.rep).priced f
  exact ⟨Nat.add_le_add_left hp.1 _,hp.2⟩

end Probe
end GI.LogSquared.Wide.Focused
end
