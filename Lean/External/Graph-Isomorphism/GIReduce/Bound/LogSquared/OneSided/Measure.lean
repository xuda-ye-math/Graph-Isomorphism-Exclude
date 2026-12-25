module

public import GIReduce.Bound.LogSquared.Labels.Merge
public import GIReduce.Bound.LogSquared.OneSided.Compare

@[expose] public section

/-!
# Bounding the joint input in an arbitrary ambient presentation
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OneSided
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L}
structure Envelope (R : Numbered k s G) (d N : ℕ) : Prop where
  min : 16 ≤ N
  degree : s + 1 ≤ N
  generators : R.gens.length ≤ N
  square : (Labels.allowance d N)^2 ≤ N

open GI.Tables.Fixed.Joint GI.Faithful.Ordinary.Table.Local
variable (D : Scope R H) (x : Job s H) (z : (Joint.Section.ofJob D x).Labels)
    (h : Envelope R d N) (hz : z.n ≤ N)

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
  have he := Size.up h₂ (total D x z h hz) (by decide : 2 ≤ 4)
  have hl := (h.min).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  rw [show 56 = 4 * 14 from rfl,Nat.pow_mul]
  apply Size.packet _ hl he (show 0 + 1 ≤ _ from le_trans (by decide) hl)
  · rw [Tables.Input.packet,List.length_map]
    have hg := Size.one h.generators
    have hz' : z.extra.gens.length ≤ N ^ 3 :=
      (Extension.label_length _ _).le.trans (extension D x h)
    simp only [addAuxiliary,productGenerators,List.length_append,List.length_map]
    exact Size.plus h₂ hg hz'
  · intro i
    exact Fin.elim0 i

end GI.LogSquared.Wide.OneSided
end
