module

public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Frame
public import GIReduce.Abelian.Preliminary.Profile.Edge

@[expose] public section

/-!
# Identifying the ordinary factors in a compressed cut
-/

namespace GI.Abelian.Preliminary.Cover.Chart.Cut

open GI.Service GI.Faithful Subgroup

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} {N : List H} (h : C.Cut q π e N)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G) (z : Test H)

variable [DecidableEq I]

abbrev Column (a : Option I) :=
  (h.factor (h.cover B hb).project (h.cover B hb).ker_project a).range

theorem padding : Subsingleton (h.Column B hb none) := by
  constructor
  rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
  exact Subtype.ext rfl

noncomputable def identify {E : ∀ i, Subgroup (K i)} (he : (listGroup N).map q = product π e E)
    (i : I) {Y : Type} [Group Y] (ρ : K i →* Y) (onto : Function.Surjective ρ)
    (ker : ρ.ker = E i) : h.Column B hb (some i) ≃* Y := by
  let φ := h.factor (h.cover B hb).project (h.cover B hb).ker_project (some i)
  let ψ := ρ.comp (h.toValid.entry i)
  have hh : φ.ker = ψ.ker := by
    apply Subgroup.ext
    intro x
    change (h.cover B hb).project (C.clip (Direct.singleton i) x.val) = 1 ↔
      h.toValid.entry i x ∈ ρ.ker
    rw [ker]
    exact h.row_zero_iff _ (h.cover B hb).ker_project he i x
  have hp : Function.Surjective ψ := onto.comp (h.toValid.entry_onto i)
  exact (QuotientGroup.quotientKerEquivRange φ).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hh).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hp))

noncomputable def plain (hN : listGroup N = q.ker) (i : I) :
    h.Column B hb (some i) ≃* K i := by
  have he : (listGroup N).map q = product π e (fun j => (⊥ : Subgroup (K j))) := by
    rw [hN,zero_product]
    rw [Subgroup.map_eq_bot_iff]
  exact h.identify B hb he i (MonoidHom.id _) Function.surjective_id
    ((MonoidHom.ker_eq_bot_iff _).mpr Function.injective_id)

noncomputable def quotient {E : ∀ i, Subgroup (K i)} [∀ i, (E i).Normal]
    (hN : listGroup N = (product π e E).comap q) (i : I) :
    h.Column B hb (some i) ≃* K i ⧸ E i := by
  have he : (listGroup N).map q = product π e E := by
    rw [hN,Subgroup.map_comap_eq_self_of_surjective h.onto]
  exact h.identify B hb he i (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
    (QuotientGroup.ker_mk' _)

open GI.Height

variable [Fintype I] (L : C.Layout) (data : h.Geometry L)
    {Y : I → Type} [∀ i, Group (Y i)] [∀ i, Finite (Y i)]
    (eqv : ∀ i, h.Column B hb (some i) ≃* Y i)

include eqv

theorem mass_eq : (h.frame B hb hg z L data).taskMass = total (fun i => mass (Y i)) := by
  refine (C.slotIndex.symm.sum_comp (fun a => mass (h.Column B hb a))).trans ?_
  have := h.padding B hb
  rw [Fintype.sum_option,mass.zero,zero_add]
  exact Finset.sum_congr rfl (fun i _ => mass.congr (eqv i))

omit [∀ i, Finite (Y i)] in
theorem log_le : (h.frame B hb hg z L data).maxLog ≤ localBits Y := by
  apply Finset.sup_le
  intro a _
  change Nat.clog 2 (Nat.card (h.Column B hb (C.slotIndex.symm a))) ≤ _
  cases C.slotIndex.symm a with
  | none =>
    rw [Nat.card_eq_one_iff_unique.mpr ⟨h.padding B hb,inferInstance⟩]
    exact Nat.zero_le _
  | some i =>
    rw [Nat.card_congr (eqv i).toEquiv]
    exact bits_le Y i

theorem potential_le : (h.frame B hb hg z L data).taskPotential ≤ peak Y := by
  apply (h.frame B hb hg z L data).potential_le (peak_nonneg Y)
  intro a ha
  change Nontrivial (h.Column B hb (C.slotIndex.symm a)) at ha
  change potential (h.Column B hb (C.slotIndex.symm a)) ≤ _
  generalize C.slotIndex.symm a = i at ha ⊢
  cases i with
  | none =>
    exact (not_nontrivial_iff_subsingleton.mpr (h.padding B hb) ha).elim
  | some i =>
    rw [potential.congr (eqv i)]
    exact part_le Y i

end GI.Abelian.Preliminary.Cover.Chart.Cut
