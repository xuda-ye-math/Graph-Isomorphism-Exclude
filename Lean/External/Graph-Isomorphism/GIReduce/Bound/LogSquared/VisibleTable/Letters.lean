module

public import GIReduce.Bound.LogSquared.VisibleTable.Merge

@[expose] public section

/-!
# Bounding natural alternating labels by the quotient degree
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VisibleTable
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal GI.LogSquared.Wide.TerminalEntry
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L} {T : Hint d R μ} (D : Scope R H)
    (h : Gateway T F c w u N) (fee : ℕ) (f : Inputs F c w u)
open GI.ChiefStep GI.Tables.Fixed.Joint GI.Tables.Label.Decode

variable (y : Job s H) (hb : (μ.comp D.embed).ker ≤ y.B)
    (hg : GammaHat d L) (z : LettersFactor (Joint.Section.ofJob D y))

include hb hg in
theorem quotient : GammaHat d (H ⧸ y.B) := by
  obtain ⟨q,ho,_⟩ := Simple.descend_range (μ.comp D.embed) (QuotientGroup.mk' y.B)
    (QuotientGroup.mk'_surjective y.B) (by rw [QuotientGroup.ker_mk']; exact hb)
  exact GammaHat.of_surjective q ho (hg.subgroup _)

include hb hg in
theorem letters (hd : 5 ≤ d) : z.v ≤ d := by
  have : IsSimpleGroup (Alt z.v) := alternatingGroup.isSimpleGroup z.enough
  have : Nontrivial (Fin z.v) := Fin.nontrivial_iff_two_le.mpr (by have := z.large; omega)
  have hc := (quotient D y hb hg).subgroup (sectionGroup y.B y.U)
  have ht := GammaHat.of_surjective z.coordinates.toMonoidHom z.coordinates.surjective hc
  let i : Fin z.count := ⟨0,z.positive⟩
  obtain ⟨f,hf⟩ := (GammaHat.of_surjective (Pi.evalMonoidHom (fun _ : Fin z.count => Alt z.v) i)
    (fun t => ⟨fun _ => t,rfl⟩) ht).simple
  have he := Nat.card_le_card_of_injective f hf
  have h₂ := two_mul_nat_card_alternatingGroup (α := Fin z.v)
  rw [Nat.card_perm,Nat.card_fin] at h₂ he
  unfold Alt at he
  by_contra! hv
  have h₃ := Nat.factorial_le hv
  rw [Nat.factorial_succ] at h₃
  have h₄ := Nat.mul_lt_mul_of_pos_right (show 2 < d+1 by omega) (Nat.factorial_pos d)
  omega

include hb hg in
theorem columns (hd : 5 ≤ d) (hk : d ≤ k) (hx : 1 < y.degree)
    (hs : Factor.ShortPower y.B y.U N) :
    (Labels.columns z (hd.trans hk) hx).n ≤ Labels.allowance d N := by
  let : IsSimpleGroup (Alt z.v) := alternatingGroup.isSimpleGroup z.enough
  let : Group.IsPerfect (Alt z.v) := GI.Alternating.perfect z.enough
  calc
    _ = 2 * (z.count * z.v) := rfl
    _ ≤ 2 * ((3 * Nat.clog 2 N) * d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul
        ((Joint.Section.ofJob D y).width z.coordinates hs) (letters D y hb hg z hd))
    _ = Labels.allowance d N := by unfold Labels.allowance; ring

end GI.LogSquared.Wide.VisibleTable
end
