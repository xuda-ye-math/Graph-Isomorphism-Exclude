module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Attachment

@[expose] public section

/-!
# Clipping away all coordinates

The first paired test in an attachment has twice as many slots as
the unpaired chart. Retaining one slot on one side removes every
slot on the other side. This requires the actual empty clip to be
the identity permutation, in addition to correct single-row masks.
-/

namespace GI.Abelian.Preliminary.Cover.Chart

variable {H Q I : Type} [Group H] [Group Q] {n : ℕ} (C : Chart H Q I n)

def EmptyClip : Prop := ∀ x : C.top.ker, C.clip (fun _ => false) x.val = 1

end GI.Abelian.Preliminary.Cover.Chart

namespace GI.Abelian.Types.Projection.Rows.Roster

open GI.Abelian.Preliminary GI.Faithful

variable {G I : Type} [Group G] {H : Subgroup G} {m w : ℕ}
    {Q : Subgroup (Equiv.Perm (Fin m))} {p : Projection H Q}
    {S : p.Rows I} [Fintype I] [AttachmentOrder I] (T : G →* Equiv.Perm (Fin w))
    (B : S.Roster) [DecidableEq I]

theorem empty_clip : (B.chart T).EmptyClip := by
  intro x
  let φ := S.numberRows T
  let place := φ.rangeRestrict.comp S.separately
  have pre : x.val ∈ place.range := by
    obtain ⟨z,hz⟩ := φ.rangeRestrict_surjective x.val
    have hz' := (B.chart_top T z).symm.trans
      ((congrArg (B.chart T).top hz).trans x.property)
    obtain ⟨f,hf⟩ := S.separately_range.ge (show z ∈ S.outer.ker from hz')
    exact ⟨f,(congrArg φ.rangeRestrict hf).trans hz⟩
  obtain ⟨f,_,hc⟩ := Masking.clip_eq (chartDomain φ.range).ρ (List.finRange _)
    (chartDomain φ.range).faithful List.mem_finRange place B.rows B.roots
    B.complete B.generated (fun _ => false) x.val pre
  have he : Masking.mask (fun _ => false) f = 1 := by
    funext i
    rfl
  exact hc.symm.trans ((congrArg place he).trans (map_one _))

end GI.Abelian.Types.Projection.Rows.Roster
