module

public import GITheory.Table.Fixed.Alternating.Block

@[expose] public section

/-!
# A smaller natural model for the second normal piece

Three-cycles in the model on the block are three-cycles upstairs.
The statement quantifies over all natural models, so a degree-six
factor can be handled by returning a list of candidates.
-/

namespace GI.Tables.Fixed.Recognition

open GI.Service GI.Alternating Equiv Subgroup

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] {s : Finset X} {n m : ℕ}

theorem restrict_model (f : G →* alternatingGroup X) (hf : Function.Injective f)
    (hr : f.range = onLetters s) :
    ∃ e : G ≃* alternatingGroup s, ∀ g, (e g).val.IsThreeCycle → (f g).val.IsThreeCycle := by
  let j : alternatingGroup s ≃* onLetters s :=
    MonoidHom.ofInjective (alternatingGroup.ofSubtype_injective (s := s))
  let k := (MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hr)
  let e := k.trans j.symm
  refine ⟨e,?_⟩
  intro g hg
  have he : alternatingGroup.ofSubtype s (e g) = f g :=
    congrArg Subtype.val (j.apply_symm_apply (k g))
  rw [← he,alternatingGroup.coe_ofSubtype,← card_support_eq_three_iff,
    Perm.support_ofSubtype,Finset.card_map]
  rw [Subsingleton.elim (Subtype.fintype fun x => x ∈ s) (Finset.Subtype.fintype s)]
  exact hg.card_support

namespace Block

variable {f : G →* alternatingGroup X} (hf : Function.Injective f)

include hf in
theorem extract (P : Piece G n) (Q : Piece P.sub m) {g : P.sub}
    (hg : g ∈ Q.sub) (b : Block f g.val s) :
    ∃ e : Q.sub ≃* alternatingGroup s,
      ∀ a, (e a).val.IsThreeCycle → (f a.val.val).val.IsThreeCycle := by
  have hr : (part f s).map f = onLetters s := map_comap_eq_self b.full
  let k := ((part f s).equivMapOfInjective f hf).trans (MulEquiv.subgroupCongr hr)
  let a := k.trans (onLettersEquiv s rfl)
  have hl : 5 ≤ Nat.card (Fin s.card) := by rw [Nat.card_fin]; exact b.large
  have := alternatingGroup.isSimpleGroup hl
  have := GI.Alternating.perfect hl
  have : IsSimpleGroup (part f s) := a.isSimpleGroup
  have : Group.IsPerfect (part f s) := Group.IsPerfect.ofSurjective
    (f := a.symm.toMonoidHom) a.symm.surjective
  have he := isolated (b.normalizes hf) P Q hg b.moves
  let q := (f.comp P.sub.subtype).comp Q.sub.subtype
  have hq : Function.Injective q :=
    (hf.comp P.sub.subtype_injective).comp Q.sub.subtype_injective
  have hl' : q.range = onLetters s := by
    rw [show q = _ from rfl,MonoidHom.range_comp,Subgroup.subtype_range,
      ← Subgroup.map_map,he,hr]
  exact restrict_model q hq hl'

end Block

def Hits (l : List G) (k : ℕ) :=
  ∀ (Y : Type) [Fintype Y] [DecidableEq Y], 5 ≤ Fintype.card Y → Fintype.card Y ≤ k →
    ∀ f : G ≃* alternatingGroup Y, ∃ g ∈ l, (f g).val.IsThreeCycle

theorem descend (f : G →* alternatingGroup X) (hf : Function.Injective f)
    (h : ∀ g ≠ 1, ∃ s, Block f g s) (P : Piece G n) (Q : Piece P.sub m)
    {k : ℕ} (hk : Fintype.card X ≤ k + 1) {l : List Q.sub} (hl : Hits l k) :
    ∃ a ∈ l, (f a.val.val).val.IsThreeCycle := by
  have : Nontrivial Q.sub := (Q.sub.nontrivial_iff_ne_bot).mpr Q.ne
  obtain ⟨g,hg,hne⟩ := Q.sub.exists_ne_one_of_nontrivial
  obtain ⟨s,hs⟩ := h g.val (fun he => hne (Subtype.ext he))
  obtain ⟨e,he⟩ := Block.extract hf P Q hg hs
  have ht : s.card ≤ k := Nat.le_of_lt_succ (hs.proper.trans_le hk)
  obtain ⟨a,ha,ha'⟩ := hl s (by rw [Fintype.card_coe]; exact hs.large)
    (by rw [Fintype.card_coe]; exact ht) e
  exact ⟨a,ha,he a ha'⟩

end GI.Tables.Fixed.Recognition
