module

public import GITheory.Group.Simple.PointLifts

@[expose] public section

/-!
# Equivariance of canonical lifts and their fixed sets
-/

namespace GI.Simple.coreLift

variable {G T : Type*} [Group G] [Group T] [Finite G] [Group.IsPerfect T]
    {p : G →* T} {A B : Subgroup G} {g : G}

theorem conjugate_le (ha : A.map p = ⊤) (he : ∀ x, x ∈ A ↔ MulAut.conj g x ∈ B) :
    coreLift p B ≤ (coreLift p A).map (MulAut.conj g).toMonoidHom := by
  obtain ⟨hle,hn,ho⟩ := spec ha
  let e := MulAut.conj g
  apply le_of_full
  · rintro _ ⟨x,hx,rfl⟩
    exact (he x).mp (hle hx)
  · apply Subgroup.le_normalizer_iff.mpr
    rintro b hb _ ⟨x,hx,rfl⟩
    obtain ⟨a,rfl⟩ := e.surjective b
    exact ⟨_,Subgroup.le_normalizer_iff.mp hn a ((he a).mpr hb) x hx,
      by simp only [map_mul,map_inv]; rfl⟩
  · apply top_unique
    intro t _
    obtain ⟨x,hx,hp⟩ := Subgroup.mem_map.mp
      (show (p g)⁻¹ * t * p g ∈ (coreLift p A).map p from ho.symm ▸ Subgroup.mem_top _)
    refine ⟨e x,⟨x,hx,rfl⟩,?_⟩
    rw [show e x = g * x * g⁻¹ from rfl, map_mul,map_mul,map_inv,hp]
    group

theorem conjugate_mem (ha : A.map p = ⊤) (hb : B.map p = ⊤)
    (he : ∀ x, x ∈ A ↔ MulAut.conj g x ∈ B) (x : G) :
    x ∈ coreLift p A ↔ MulAut.conj g x ∈ coreLift p B := by
  have he' (y : G) : y ∈ B ↔ MulAut.conj g⁻¹ y ∈ A := by
    rw [he, map_inv, MulAut.apply_inv_self]
  constructor
  · intro hx
    obtain ⟨y,hy,hy'⟩ := conjugate_le hb he' hx
    have heq : MulAut.conj g x = y := by
      rw [← hy']
      change MulAut.conj g (MulAut.conj g⁻¹ y) = y
      rw [map_inv, MulAut.apply_inv_self]
    exact heq.symm ▸ hy
  · intro hx
    obtain ⟨y,hy,hy'⟩ := conjugate_le ha he hx
    exact (MulAut.conj g).injective hy' ▸ hy

end GI.Simple.coreLift

namespace GI.RightAction.Covers

open Simple

variable {G X T : Type*} [Group G] [Group T] [Finite G] [Group.IsPerfect T]
    {ρ : RightAction G X} {p : G →* T} {k : ℕ} (h : ρ.Covers p k)

include h

theorem equivariant [DecidableEq X] (s : Finset X) (hs : s.card ≤ k) (g : G) (y : X) :
    ρ.act y g ∈ ρ.liftFixed p (s.image (ρ.actEquiv g)) ↔ y ∈ ρ.liftFixed p s := by
  let t := s.image (ρ.actEquiv g)
  let e := MulAut.conj g⁻¹
  have he (x : G) (z : X) : ρ.act (ρ.act z g) (e x) = ρ.act (ρ.act z x) g := by
    rw [show e x = g⁻¹ * x * (g⁻¹)⁻¹ from rfl, inv_inv, act_mul, act_mul, act_inv]
  have hinv (x : G) : x ∈ ρ.atPoints s ↔ e x ∈ ρ.atPoints t := by
    rw [mem_atPoints,mem_atPoints]
    constructor
    · intro hx a ha
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
      rw [actEquiv_apply,he,hx z hz]
    · intro hx z hz
      have ht := hx _ (Finset.mem_image_of_mem (ρ.actEquiv g) hz)
      rw [actEquiv_apply,he] at ht
      exact (ρ.actEquiv g).injective ht
  have hm := coreLift.conjugate_mem (h s hs) (h t (Finset.card_image_le.trans hs)) hinv
  constructor
  · intro hy x hx
    have ht : ρ.act (ρ.act y g) (e x) = ρ.act y g := hy ((hm x).mp hx)
    rw [he] at ht
    exact (ρ.actEquiv g).injective ht
  · intro hy a ha
    obtain ⟨x,rfl⟩ := e.surjective a
    rw [mem_stabilizer,he]
    exact congrArg (fun z => ρ.act z g) (show ρ.act y x = y from hy ((hm x).mpr ha))

end GI.RightAction.Covers
