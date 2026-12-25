module

public import GITheory.Group.Height.Class
public import GITheory.Group.Height.Images

@[expose] public section

/-!
# Quotient closure and nesting of height classes

Both facts hold before subgroup closure. The quotient of a normal
witness still supplies all required simple tests by composition.
-/

namespace GI.Height

open Function

variable {G H S T : Type} [Group G] [Group H] [Group S] [Group T]
    {F : Subgroup G} [F.Normal] {E : Subgroup H} [E.Normal] {d : G} {e : H}

theorem Controls.descend {p : E →* T} (q : F →* E) (hq : Surjective q)
    (he : ∀ x : F, q (MulAut.conjNormal d x) = MulAut.conjNormal e (q x))
    (h : Controls (p.comp q) d) : Controls p e := by
  constructor
  · intro y hy
    obtain ⟨x,rfl⟩ := hq y
    rw [← he]
    exact h.kernel x hy
  intro hi
  obtain ⟨t,ht⟩ := h.inner hi
  refine ⟨t,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hq y
  rw [← he]
  exact ht x

theorem conjugate_map (f : G →* H) [hn : (F.map f).Normal] (g : G) (x : F) :
    f.subgroupMap F (MulAut.conjNormal g x) =
      MulAut.conjNormal (f g) (f.subgroupMap F x) := by
  apply Subtype.ext
  change f (g*x.val*g⁻¹) = f g * f x.val * (f g)⁻¹
  rw [map_mul,map_mul,map_inv]

variable [Finite G] [Finite H] {j k : ℕ}

namespace At

theorem image (h : At j G) (f : G →* H) (hf : Surjective f) : At j H := by
  induction j using Nat.strong_induction_on generalizing G H with
  | ind j ih =>
    cases j with
    | zero =>
      rw [zero] at h ⊢
      exact hf.subsingleton
    | succ j =>
      obtain ⟨F,hn,hl,hu,hp⟩ := (succ _ _).mp h
      have := hn.map f hf
      apply Witness.at_succ (F := F.map f)
      refine ⟨hl.image _ (f.subgroupMap_surjective F),?_,?_⟩
      · exact ih j (by omega) hu (QuotientGroup.map F (F.map f) f (Subgroup.le_comap_map _ _))
          (QuotientGroup.map_surjective_of_surjective _ _ _
            (QuotientGroup.mk_surjective.comp hf) _)
      intro T _ _ _ _ p hs
      obtain ⟨ht,D,hd,ha,hc⟩ := hp T (p.comp (f.subgroupMap F))
        (hs.comp (f.subgroupMap_surjective F))
      have := hd.map f hf
      refine ⟨ht,D.map f,inferInstance,?_,?_⟩
      · exact ih _ (Nat.sub_lt (Nat.succ_pos j) (price_pos T)) ha
          (QuotientGroup.map D (D.map f) f (Subgroup.le_comap_map _ _))
          (QuotientGroup.map_surjective_of_surjective _ _ _
            (QuotientGroup.mk_surjective.comp hf) _)
      rintro _ ⟨g,hg,rfl⟩
      exact (hc g hg).descend _ (f.subgroupMap_surjective F) (conjugate_map f g)

theorem equiv (h : At j G) (e : G ≃* H) : At j H := h.image e.toMonoidHom e.surjective

theorem quotient (h : At j G) (N : Subgroup G) [N.Normal] : At j (G ⧸ N) :=
  h.image _ (QuotientGroup.mk'_surjective N)

theorem next (h : At j G) : At (j+1) G :=
  (Witness.abelian ⊥ (h.equiv QuotientGroup.quotientBot.symm)).at_succ

theorem mono (h : At j G) (hk : j ≤ k) : At k G := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.next

theorem subsingleton (G : Type) [Group G] [Finite G] [Subsingleton G] (j : ℕ) : At j G :=
  ((zero G).mpr inferInstance).mono (Nat.zero_le _)

theorem top (G : Type) [Group G] [Finite G] (j : ℕ) : At j (G ⧸ (⊤ : Subgroup G)) := by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) :=
    not_nontrivial_iff_subsingleton.mp (fun h => QuotientGroup.nontrivial_iff.mp h rfl)
  exact subsingleton _ _

theorem abelian [IsMulCommutative G] : At 1 G :=
  (Witness.abelian ⊤ (top _ 0)).at_succ

end At

end GI.Height


