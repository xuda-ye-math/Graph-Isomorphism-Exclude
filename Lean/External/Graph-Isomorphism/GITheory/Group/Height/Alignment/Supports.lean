module

public import GITheory.Group.Height.Alignment.Projection
public import GITheory.Group.Height.Proper.Minimal

@[expose] public section

/-!
# A common supported simple group on all positions

Transitivity on the positions transports detection by the last residual.
The supports have a common size because the corresponding images are
isomorphic. Their kernels either are all distinct or each has a partner.
-/

namespace GI.Height.Alignment

open Function Subgroup

variable {P T I : Type} [Group P] [Group T] {F A : Subgroup P} [F.Normal]
    {t j s : ℕ} {p : I → F →* T} {W : Subgroup A} [W.Normal]
    {e : T ≃* alternatingGroup (Fin t)} {hw : W ≤ F.comap A.subtype}
    {u : I → Finset (Fin t)}

structure Supports (p : I → F →* T) (e : T ≃* alternatingGroup (Fin t))
    (hw : W ≤ F.comap A.subtype) (s : ℕ) (u : I → Finset (Fin t)) : Prop where
  survives : Survives t s
  card : ∀ i, (u i).card = s
  image : ∀ i, (reading p hw i).range.map e.toMonoidHom = GI.Alternating.onLetters (u i)

omit [W.Normal] [F.Normal] in
noncomputable def supportedEquiv {f : W →* T} {a : Finset (Fin t)}
    (he : f.range.map e.toMonoidHom = GI.Alternating.onLetters a) (hs : a.card = s) :
    f.range ≃* alternatingGroup (Fin s) :=
  (e.subgroupMap _).trans ((MulEquiv.subgroupCongr he).trans (GI.Alternating.onLettersEquiv _ hs))

theorem supports [Finite P]
    (main : CFSG.Factors) (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)
    (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t) (e : T ≃* alternatingGroup (Fin t))
    (r : Proper.Row p) (ha : Transitive A p)
    (hp : ∀ i, Paid (j+1) (p i)) (hw : residual j A ≤ F.comap A.subtype)
    (hn : ¬ At j A) : ∃ s u, Supports p e hw s u := by
  obtain ⟨x,hx⟩ : ∃ x : residual j A, x ≠ 1 := by
    by_contra! he
    exact hn (residual.bot.mp (bot_unique fun y hy =>
      mem_bot.mpr (congrArg (fun w : residual j A => w.val) (he ⟨y,hy⟩))))
  obtain ⟨k,hk⟩ : ∃ k, reading p hw k x ≠ 1 := by
    by_contra! he
    exact hx (separates hw r x he)
  have hh (i : I) : ∃ a : Finset (Fin t), Survives t a.card ∧
      (reading p hw i).range.map e.toMonoidHom = GI.Alternating.onLetters a := by
    obtain ⟨g,hg⟩ := ha.move hw k i
    let y := MulAut.conjNormal g x
    have hy : reading p hw i y ≠ 1 := mt (hg x).mp hk
    let v := e.toMonoidHom.comp (p i)
    have hv : Paid (j+1) v := (hp i).equiv e (fun _ => rfl)
    have hu : v (restrict A.subtype hw y) ≠ 1 := fun h =>
      hy (e.injective (h.trans (map_one e).symm))
    obtain ⟨a,hs,hq⟩ := coordinate main estimates ht hII v (e.surjective.comp (r.onto i)) hv hw y hu
    exact ⟨a,hs,(MonoidHom.map_range _ _).trans hq⟩
  choose u hl he using hh
  refine ⟨(u k).card,u,hl k,fun i => ?_,he⟩
  obtain ⟨w⟩ := ha.range_equiv hw i k
  have h₁ := letters_eq ((by decide : 5 ≤ 7).trans (hl i).lower) (supportedEquiv (he i) rfl)
  have h₂ := letters_eq ((by decide : 5 ≤ 7).trans (hl k).lower) (supportedEquiv (he k) rfl)
  exact h₁.symm.trans ((letters_congr w).trans h₂)

namespace Supports

variable (b : Supports p e hw s u)

noncomputable def equiv (i : I) : (reading p hw i).range ≃* alternatingGroup (Fin s) :=
  supportedEquiv (b.image i) (b.card i)

noncomputable def project (i : I) : W →* alternatingGroup (Fin s) :=
  (b.equiv i).toMonoidHom.comp (reading p hw i).rangeRestrict

omit [F.Normal] [W.Normal] in
theorem project_one (i : I) (x : W) : b.project i x = 1 ↔ reading p hw i x = 1 :=
  (map_eq_one_iff (b.equiv i) (b.equiv i).injective).trans Subtype.ext_iff

omit [F.Normal] [W.Normal] in
theorem project_ker (i : I) : (b.project i).ker = (reading p hw i).ker :=
  Subgroup.ext (b.project_one i)

theorem row (r : Proper.Row p) (ha : Transitive A p)
    (hd : Injective fun i => (reading p hw i).ker) : Proper.Row b.project where
  onto i := (b.equiv i).surjective.comp (reading p hw i).rangeRestrict_surjective
  separate x hx := separates hw r x (fun i => (b.project_one i x).mp (hx i))
  distinct i k h := hd ((b.project_ker i).symm.trans (h.trans (b.project_ker k)))
  transitive i k := by
    obtain ⟨a,ha⟩ := ha.move hw i k
    exact ⟨a,fun x => (b.project_one _ _).trans ((ha x).trans (b.project_one _ _).symm)⟩

end Supports

theorem partners [Finite I] [IsSimpleGroup T] [Group.IsPerfect T]
    (r : Proper.Row p) (ha : Transitive A p)
    (hd : ¬ Injective fun i => (reading p hw i).ker) (k : I) :
    ∃ l, k ≠ l ∧ (reading p hw k).ker = (reading p hw l).ker := by
  unfold Injective at hd
  push Not at hd
  obtain ⟨i,j,hij,hne⟩ := hd
  obtain ⟨a,hg⟩ := ha i k
  have hk := (r.position _ _ _).mpr hg
  have hmove (l : I) (x : W) :
      reading p hw (Simple.indexPerm r.equiv a.val l) (MulAut.conjNormal a x) = 1 ↔
      reading p hw l x = 1 := by
    rw [reading,MonoidHom.comp_apply,restrict_commute]
    exact r.transport _ _ _
  refine ⟨Simple.indexPerm r.equiv a.val j,?_,?_⟩
  · rw [← hk]
    exact (Simple.indexPerm r.equiv a.val).injective.ne hne
  rw [← hk]
  ext x
  obtain ⟨y,rfl⟩ := (MulAut.conjNormal a : MulAut W).surjective x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,hmove,hmove]
  exact SetLike.ext_iff.mp hij y

end GI.Height.Alignment
