module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Subgroup.Center

@[expose] public section

/-!
# Transport of normalized p-subgroups through a central quotient

For a central map the preimage of the image of a Sylow subgroup
normalizes that Sylow subgroup. Hence every p-subgroup in the preimage
already lies in the Sylow subgroup. Intersecting a smaller preimage
with the Sylow subgroup therefore gives a lift stable under its
normalizer, even when the central kernel has p-torsion.
-/

namespace GI.Height.OuterBudget.Quad.Sylows

open Subgroup

variable {G T : Type*} [Group G] [Group T] {p : ℕ}

private theorem lift_image (q : G →* T) (S : Sylow p G) {X : Subgroup T}
    (hX : X ≤ S.toSubgroup.map q) :
    (X.comap q ⊓ S.toSubgroup : Subgroup G).map q = X := by
  refine le_antisymm (map_le_iff_le_comap.mpr inf_le_left) ?_
  intro x hx
  obtain ⟨s,hs,rfl⟩ := hX hx
  exact ⟨s,⟨hx,hs⟩,rfl⟩

private theorem normalize_lift (q : G →* T) (hk : q.ker ≤ center G)
    (S : Sylow p G) {X : Subgroup T} (hX : X ≤ S.toSubgroup.map q)
    {R : Subgroup G} (hR : R.map q ≤ normalizer X) :
    R ≤ normalizer (X.comap q ⊓ S.toSubgroup : Subgroup G) := by
  have hN : X.comap q ≤ normalizer (S : Set G) := by
    apply (comap_mono hX).trans
    rw [comap_map_eq]
    exact sup_le le_normalizer (hk.trans (center_le_normalizer _))
  have hC : R ≤ normalizer (X.comap q) :=
    (map_le_iff_le_comap.mp hR).trans (le_normalizer_comap q)
  apply le_normalizer_iff.mpr
  intro r hr x hx
  let B := X.comap q ⊓ S.toSubgroup
  let f := (MulAut.conj r).toMonoidHom
  have hB : B.map f ≤ X.comap q := by
    rintro _ ⟨b,hb,rfl⟩
    exact (hC hr b).mp hb.1
  have hp : IsPGroup p (B.map f) := S.isPGroup.to_inf_right.map f
  have hS : B.map f ≤ S.toSubgroup :=
    sup_eq_right.mp (S.maximal_isPGroup.eq_of_ge (hp.to_sup_of_normal_right' S.isPGroup
      (hB.trans hN)) le_sup_right)
  exact ⟨(hC hr x).mp hx.1,hS ⟨x,hx,rfl⟩⟩

/-- Transport the largest p-subgroup normalized by a Sylow overgroup.
The two witnesses are the full preimage of the transported overgroup
and the intersection of the transported preimage with the fixed Sylow. -/
theorem transfer_explicit (q : G →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ center G) (S : Sylow p G) {P H : Subgroup G}
    (hP : S.toSubgroup ≤ P) (hH : H ≤ S.toSubgroup)
    (hn : P ≤ normalizer H)
    (hmax : ∀ M : Subgroup G, IsPGroup p M → P ≤ normalizer M → M ≤ H)
    (a : MulAut T) (ha : (S.toSubgroup.map q).map a.toMonoidHom = S.toSubgroup.map q) :
    let P' := ((P.map q).map a.toMonoidHom).comap q
    let A := ((H.map q).map a.toMonoidHom).comap q ⊓ S.toSubgroup
    S.toSubgroup ≤ P' ∧ A ≤ S.toSubgroup ∧ P' ≤ normalizer A ∧
      (∀ M : Subgroup G, IsPGroup p M → P' ≤ normalizer M → M ≤ A) ∧
      A.map q = (H.map q).map a.toMonoidHom := by
  intro P' A
  have hP' : S.toSubgroup ≤ P' := by
    apply map_le_iff_le_comap.mp
    exact ha.ge.trans (map_mono (map_mono hP))
  have hH' : (H.map q).map a.toMonoidHom ≤ S.toSubgroup.map q :=
    (map_mono (map_mono hH)).trans ha.le
  have hqP : P'.map q = (P.map q).map a.toMonoidHom :=
    map_comap_eq_self_of_surjective hq _
  refine ⟨hP',inf_le_right,normalize_lift q hk S hH' ?_,?_,lift_image q S hH'⟩
  · rw [hqP]
    exact (map_mono ((map_mono hn).trans (le_normalizer_map q))).trans
      (le_normalizer_map _)
  intro M hp hm
  have hMS : M ≤ S.toSubgroup :=
    sup_eq_right.mp (S.maximal_isPGroup.eq_of_ge (hp.to_sup_of_normal_left' S.isPGroup
      (hP'.trans hm)) le_sup_right)
  let X := (M.map q).comap a.toMonoidHom
  have hX : X ≤ S.toSubgroup.map q := by
    apply (comap_mono (map_mono hMS)).trans
    exact (congrArg (Subgroup.comap a.toMonoidHom) ha.symm).le.trans
      (comap_map_eq_self_of_injective a.injective _).le
  have hNX : P.map q ≤ normalizer X := by
    apply le_trans _ (le_normalizer_comap a.toMonoidHom)
    rw [← map_le_iff_le_comap,← hqP]
    exact (map_mono hm).trans (le_normalizer_map q)
  have hback : X ≤ H.map q :=
    (lift_image q S hX).ge.trans (map_mono
      (hmax _ S.isPGroup.to_inf_right (normalize_lift q hk S hX hNX)))
  refine le_inf (map_le_iff_le_comap.mp ?_) hMS
  exact (map_comap_eq_self_of_surjective (f := a.toMonoidHom) a.surjective
    (M.map q)).ge.trans (map_mono hback)

/-- Existential form for applications that recognize the transported pair. -/
theorem transfer (q : G →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ center G) (S : Sylow p G) {P H : Subgroup G}
    (hP : S.toSubgroup ≤ P) (hH : H ≤ S.toSubgroup)
    (hn : P ≤ normalizer H)
    (hmax : ∀ M : Subgroup G, IsPGroup p M → P ≤ normalizer M → M ≤ H)
    (a : MulAut T) (ha : (S.toSubgroup.map q).map a.toMonoidHom = S.toSubgroup.map q) :
    ∃ P' A : Subgroup G, S.toSubgroup ≤ P' ∧ A ≤ S.toSubgroup ∧ P' ≤ normalizer A ∧
      (∀ M : Subgroup G, IsPGroup p M → P' ≤ normalizer M → M ≤ A) ∧
      A.map q = (H.map q).map a.toMonoidHom :=
  ⟨_,_,transfer_explicit q hq hk S hP hH hn hmax a ha⟩

end GI.Height.OuterBudget.Quad.Sylows
