module

public import GITheory.Group.Height.Alignment.Moved
public import GITheory.Group.Height.Section.Closure

@[expose] public section

/-!
# Support in an alternating coordinate of a row

The controlling residual preserves each old kernel. Its automorphism
of a large alternating factor acts by a permutation of the natural
letters. On the last residual that permutation is the original reading
of the coordinate itself.
-/

namespace GI.Height.Alignment

open Function Subgroup

variable {P T I : Type} [Group P] [Finite P] [Group T] {F A : Subgroup P} [F.Normal]
    {t j : ℕ} {p : I → F →* T}

theorem coordinate (main : CFSG.Factors) (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)
    (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t)
    (u : F →* alternatingGroup (Fin t)) (hu : Surjective u) (hp : Paid (j+1) u)
    (hw : residual j A ≤ F.comap A.subtype) (x : residual j A)
    (hx : u (restrict A.subtype hw x) ≠ 1) :
    ∃ s : Finset (Fin t), Survives t s.card ∧
      (u.comp (restrict A.subtype hw)).range = GI.Alternating.onLetters s := by
  let L := alternatingGroup (Fin t)
  have he : price L = Alternating.price t := price_alt ht (MulEquiv.refl L)
  obtain ⟨hb,hc⟩ := paid_iff.mp hp
  let k := j+1-price L
  have hk : k ≤ j := by
    have := Alternating.positive ht
    unfold k
    rw [he]
    unfold Alternating.price multiplier
    omega
  have hl := residual.antitone A hk
  have hd : residual k A ≤ (stabilizer u).comap A.subtype := fun a ha =>
    Controls.mem hc (residual.preserved_of_estimates main estimates A.subtype k ha)
  have h5 : 5 ≤ Nat.card (Fin t) := by rwa [Nat.card_fin]
  have := alternatingGroup.isSimpleGroup h5
  have := GI.Alternating.perfect h5
  let q := (stabilizer.action hu).comp (restrict A.subtype hd)
  let σ := MulEquiv.ofBijective _ (GI.Alternating.conjugation_bijective
    (show 7 ≤ Nat.card (Fin t) by rw [Nat.card_fin]; have := Alternating.large ht hII; omega))
  have hq (w : residual j A) : q (inclusion hl w) = MulAut.conj (u (restrict A.subtype hw w)) := by
    apply MulEquiv.ext
    intro y
    obtain ⟨z,rfl⟩ := hu y
    rw [MulAut.conj_apply,← map_inv,← map_mul,← map_mul]
    exact stabilizer.action_apply hu (restrict A.subtype hd (inclusion hl w)) z
  have hp' : Alternating.price t ≤ j+1 := he.ge.trans hb
  have ha : At (j+1-Alternating.price t) (A ⧸ residual k A) := by
    rw [← he]
    exact residual.quotient _ _
  refine support main estimates ht hII hp' ha hl (σ.symm.toMonoidHom.comp q)
    (Nat.card_fin _).le _ ?_ x hx
  intro w
  change (u (restrict A.subtype hw w)).val = σ.symm (q (inclusion hl w))
  apply σ.injective
  rw [σ.apply_symm_apply,hq]
  exact MulAut.conjNormal_val

/-- Transitivity on the row coordinates is enough, even if the subgroup
has smaller image modulo the whole inner product. -/
def Transitive (A : Subgroup P) (p : I → F →* T) : Prop :=
  ∀ i k, ∃ a : A, ∀ x : F, p k (MulAut.conjNormal a.val x) = 1 ↔ p i x = 1

variable {W : Subgroup A} [W.Normal] (hw : W ≤ F.comap A.subtype)

def reading (p : I → F →* T) (hw : W ≤ F.comap A.subtype) (i : I) : W →* T :=
  (p i).comp (restrict A.subtype hw)

omit [Finite P] [W.Normal] in
theorem separates (r : Proper.Row p) (w : W) (h : ∀ i, reading p hw i w = 1) : w = 1 :=
  Subtype.ext (Subtype.ext (congrArg (fun x : F => x.val) (r.separate _ h)))

omit [Finite P] in
theorem Transitive.move (h : Transitive A p) (i k : I) :
    ∃ a : A, ∀ w : W, reading p hw k (MulAut.conjNormal a w) = 1 ↔ reading p hw i w = 1 := by
  obtain ⟨a,ha⟩ := h i k
  refine ⟨a,fun w => ?_⟩
  rw [reading,MonoidHom.comp_apply,restrict_commute]
  exact ha _

omit [Finite P] in
theorem Transitive.range_equiv (h : Transitive A p) (i k : I) :
    Nonempty ((reading p hw i).range ≃* (reading p hw k).range) := by
  obtain ⟨a,ha⟩ := h.move hw i k
  let f := reading p hw i
  let g := (reading p hw k).comp (MulAut.conjNormal a).toMonoidHom
  have hk : f.ker = g.ker := Subgroup.ext fun w => (ha w).symm
  have he : g.range = (reading p hw k).range := by
    rw [show g = _ from rfl,MonoidHom.range_comp,
      (MonoidHom.range_eq_top (f := (MulAut.conjNormal a : MulAut W).toMonoidHom)).mpr
        (MulAut.conjNormal a : MulAut W).surjective,Subgroup.map_top]
  exact ⟨(QuotientGroup.quotientKerEquivRange f).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hk).trans
      ((QuotientGroup.quotientKerEquivRange g).trans (MulEquiv.subgroupCongr he)))⟩

end GI.Height.Alignment
