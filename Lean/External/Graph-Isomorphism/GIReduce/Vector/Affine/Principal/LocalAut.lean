module

public import GIReduce.Vector.Affine.Assembly.Support

@[expose] public section

/-!
# Coordinates for the full conjugation quotient

On a fixed row the transported automorphism is the identity exactly
when the acting element centralizes the direct factor in that row.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)

theorem fixed_iff (i : w.Index) (g : N.G) :
    w.labels.act i g = i ↔ w.q g ∈ normalizer (w.image i : Set _) := by
  refine ⟨fun h => w.normalizes i ⟨g,h⟩,fun h => ?_⟩
  apply w.injective
  apply Subgroup.map_injective w.S.subtype_injective
  rw [← image,← image,w.map_image]
  exact mem_normalizer_iff_map_conj_eq.mp ((normalizer _).inv_mem h)

theorem upper_fixes (i : w.Index) {g : N.G} (hg : g ∈ w.U) : w.labels.act i g = i := by
  apply (w.fixed_iff _ _).mpr
  have h : w.q g ∈ w.S := mem_map_of_mem _ hg
  exact le_normalizer_map w.S.subtype
    ⟨⟨_,h⟩,(Subgroup.normalizer_eq_top (w.factor i)).ge (Subgroup.mem_top _),rfl⟩

theorem fixed_if_central (i : w.Index) {g : N.G}
    (hg : w.q g ∈ centralizer (w.image i : Set _)) : w.labels.act i g = i :=
  (w.fixed_iff _ _).mpr (centralizer_le_normalizer _ hg)

theorem central_all_iff (g : N.G) :
    (∀ i, w.q g ∈ centralizer (w.image i : Set _)) ↔
    ∀ a ∈ w.U, w.q a * w.q g = w.q g * w.q a := by
  constructor
  · intro h
    have he : w.U ≤ (centralizer {w.q g}).comap w.q := by
      rw [← w.together]
      exact iSup_le (fun i a ha => mem_centralizer_singleton_iff.mpr
        (mem_centralizer_iff.mp (h i) _ ha))
    exact fun a ha => mem_centralizer_singleton_iff.mp (he ha)
  · intro h i
    apply mem_centralizer_iff.mpr
    intro y hy
    obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective w.B y
    have hm : w.q a ∈ w.image i := ha.symm ▸ hy
    exact ha ▸ h a (w.upper_le i hm)

variable [DecidableEq P] (i j : w.Index)

def factorRoute : w.image i ≃* w.image j :=
  let c := MulAut.conj (w.q (w.send i j))⁻¹
  (c.subgroupMap (w.image i)).trans
    (MulEquiv.subgroupCongr ((w.map_image i (w.send i j)).symm.trans
      (congrArg w.image (w.send_spec i j))))

theorem factorRoute_apply (a : w.image i) :
    (w.factorRoute i j a).val = MulAut.conj (w.q (w.send i j))⁻¹ a.val := rfl

theorem local_ker (g : N.G) (hg : w.labels.act j g = j) :
    w.conjugation i (w.route i j g) = 1 ↔ w.q g ∈ centralizer (w.image j : Set _) := by
  rw [← MonoidHom.mem_ker,w.ker_iff]
  let c := MulAut.conj (w.q (w.send i j))⁻¹
  have he : c (w.q (w.route i j g).val) = w.q g := by
    rw [show c = _ from rfl,MulAut.conj_apply]
    simp [route,hg,mul_assoc]
  have hm (a : w.image i) :
      a.val * w.q (w.route i j g).val = w.q (w.route i j g).val * a.val ↔
      (w.factorRoute i j a).val * w.q g = w.q g * (w.factorRoute i j a).val := by
    rw [← c.injective.eq_iff,map_mul,map_mul,he]
    rfl
  constructor
  · intro h
    apply mem_centralizer_iff.mpr
    intro a ha
    obtain ⟨b,hb⟩ := (w.factorRoute i j).surjective ⟨a,ha⟩
    have hx := (hm b).mp (mem_centralizer_iff.mp h _ b.property)
    rw [hb] at hx
    exact hx
  · intro h
    exact mem_centralizer_iff.mpr (fun a ha => (hm ⟨a,ha⟩).mpr
      (mem_centralizer_iff.mp h _ (w.factorRoute i j ⟨a,ha⟩).property))

end GI.Vector.Affine.Job.Seed
