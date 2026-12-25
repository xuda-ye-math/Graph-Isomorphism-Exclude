module

public import GIReduce.Bound.LogSquared.Labels.Compare

@[expose] public section

/-!
# Measuring the joint action without an order bound

The empty local presentation records the two generator lists.
Both lists are charged before any query is sent.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Labels
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)

open GI.Tables.Fixed GI.Tables.Fixed.Joint
variable {H : Type} [Group H] (D : Scope R H) (x : Job s H)
    (z : (Joint.Section.ofJob D x).Labels)
    (h : SplitFrame.Fits S F c w u N (Wide.width d w)) (hz : z.n ≤ N)

include h
theorem extension : (Joint.Section.ofJob D x).extension.gens.length ≤ N ^ 3 := by
  have hs := Nat.pow_le_pow_left ((Nat.le_succ _).trans h.degree) 2
  exact (Joint.Section.ofJob D x).extension_length.trans (Size.add ((by decide : 2 ≤ 16).trans h.min) hs hs)

include hz in
theorem total : s + z.n + 1 ≤ N ^ 2 := by
  have hn : z.n ≤ N := hz
  rw [Nat.add_right_comm]
  exact Size.add ((by decide : 2 ≤ 16).trans h.min) (Size.one h.degree) (Size.one hn)

include hz in
theorem local_size : z.localInput.measure (addAuxiliary R z.extra) ≤ N ^ 56 := by
  have h₂ := (by decide : 2 ≤ 16).trans h.min
  have he := Size.up h₂ (total S D x z h hz) (by decide : 2 ≤ 4)
  have hl := (h.min).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  rw [show 56 = 4 * 14 from rfl,Nat.pow_mul]
  apply Size.packet _ hl he (show 0 + 1 ≤ _ from le_trans (by decide) hl)
  · rw [Tables.Input.packet,List.length_map]
    have hg := Size.one h.generators
    have hz' : z.extra.gens.length ≤ N ^ 3 :=
      (Extension.label_length _ _).le.trans (extension S D x h)
    simp only [addAuxiliary,productGenerators,List.length_append,List.length_map]
    exact Size.plus h₂ hg hz'
  · intro i
    exact Fin.elim0 i

end GI.LogSquared.Wide.Labels
end
