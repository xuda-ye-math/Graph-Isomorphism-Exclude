module

public import Mathlib.Algebra.Group.Shrink
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.Subgroup.Simple

@[expose] public section

/-!
# Restricted simple sections

A section is a quotient of a subgroup. G1's two classes are characterized
by testing all simple sections. The test groups can live in `Type` since
every finite group admits an isomorphic copy there.
-/

namespace GI

variable {G H S : Type*} [Group G] [Group H] [Group S] {d : ℕ}

/-- `S` is the image of some subgroup of `G`. -/
def IsSection (G S : Type*) [Group G] [Group S] : Prop :=
  ∃ K : Subgroup G, ∃ f : K →* S, Function.Surjective f

namespace IsSection

theorem of_surjective (f : G →* S) (hf : Function.Surjective f) : IsSection G S :=
  ⟨⊤, f.comp (Subgroup.topEquiv (G := G)).toMonoidHom, hf.comp (Subgroup.topEquiv (G := G)).surjective⟩

/-- Two maps out of a common group present a section if the first is
injective and the second is surjective. -/
theorem of_maps (i : G →* H) (hi : Function.Injective i)
    (f : G →* S) (hf : Function.Surjective f) : IsSection H S := by
  let e := MulEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  exact ⟨i.range, f.comp e.symm.toMonoidHom, hf.comp e.symm.surjective⟩

theorem along_injective (hs : IsSection G S) (i : G →* H) (hi : Function.Injective i) :
    IsSection H S := by
  obtain ⟨K, f, hf⟩ := hs
  exact of_maps (i.comp K.subtype) (hi.comp K.subtype_injective) f hf

theorem along_surjective (hs : IsSection H S) (p : G →* H) (hp : Function.Surjective p) :
    IsSection G S := by
  obtain ⟨K, f, hf⟩ := hs
  exact ⟨K.comap p, f.comp (p.subgroupComap K), hf.comp (p.subgroupComap_surjective K hp)⟩

theorem trans (h₁ : IsSection G H) (h₂ : IsSection H S) : IsSection G S := by
  obtain ⟨K, f, hf⟩ := h₁
  exact (h₂.along_surjective f hf).along_injective K.subtype K.subtype_injective

/-- The part mapping to the identity either fills the simple quotient or
vanishes there. In the latter case the map descends to the image. -/
theorem simple_extension [IsSimpleGroup S] (hs : IsSection G S) (f : G →* H) :
    IsSection f.ker S ∨ IsSection H S := by
  obtain ⟨K, p, hp⟩ := hs
  let g := f.comp K.subtype
  rcases (g.normal_ker.map p hp).eq_bot_or_eq_top with h | h
  · right
    have hker : g.rangeRestrict.ker ≤ p.ker := by
      rw [g.ker_rangeRestrict]
      exact (g.ker.map_eq_bot_iff).mp h
    let q : {q : K →* S // g.rangeRestrict.ker ≤ q.ker} := ⟨p, hker⟩
    refine ⟨g.range, g.rangeRestrict.liftOfSurjective g.rangeRestrict_surjective q, ?_⟩
    intro s
    obtain ⟨x, rfl⟩ := hp s
    exact ⟨g.rangeRestrict x, g.rangeRestrict.liftOfRightInverse_comp_apply _
      (Function.rightInverse_surjInv g.rangeRestrict_surjective) q x⟩
  · left
    let i : g.ker →* f.ker :=
      (K.subtype.comp g.ker.subtype).codRestrict f.ker (fun x => x.2)
    refine of_maps i (fun x y hxy => Subtype.ext (Subtype.ext (congrArg (fun a : f.ker => (a : G)) hxy)))
      (p.comp g.ker.subtype) ?_
    intro s
    have hs : s ∈ g.ker.map p := h.symm ▸ Subgroup.mem_top s
    obtain ⟨x, hx, rfl⟩ := hs
    exact ⟨⟨x, hx⟩, rfl⟩

/-- A simple section of a subgroup of a finite product already occurs
in some coordinate. No surjectivity of the coordinate maps is required. -/
theorem simple_family [IsSimpleGroup S] {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)]
    (s : Set ι) (hs : s.Finite) (f : ∀ i, G →* A i)
    (hsep : ∀ x y, (∀ i ∈ s, f i x = f i y) → x = y) (h : IsSection G S) :
    ∃ i ∈ s, IsSection (A i) S := by
  induction s, hs using Set.Finite.induction_on generalizing G with
  | empty =>
    have : Subsingleton G := ⟨fun x y => hsep x y fun _ hi => False.elim hi⟩
    obtain ⟨K, p, hp⟩ := h
    obtain ⟨x, y, hxy⟩ := hp.nontrivial
    exact False.elim (hxy (Subsingleton.elim x y))
  | @insert a s _ _ ih =>
    rcases h.simple_extension (f a) with hk | ha
    · have hker : ∀ x y : (f a).ker, (∀ i ∈ s, f i x = f i y) → x = y := by
        intro x y hxy
        apply Subtype.ext
        apply hsep
        intro i hi
        rcases hi with rfl | hi
        · exact (MonoidHom.mem_ker.mp x.2).trans (MonoidHom.mem_ker.mp y.2).symm
        · exact hxy i hi
      obtain ⟨i, hi, hsec⟩ := ih (fun i => (f i).comp (f a).ker.subtype) hker hk
      exact ⟨i, Set.mem_insert_of_mem a hi, hsec⟩
    · exact ⟨a, Set.mem_insert a s, ha⟩

end IsSection

/-- A permutation representation on at most `d` points, padded to `d` by
fixed points. -/
def EmbedsSym (d : ℕ) (S : Type*) [Group S] : Prop :=
  ∃ f : S →* Equiv.Perm (Fin d), Function.Injective f

/-- A proper subgroup of a simple group gives a faithful coset action. -/
theorem embedsSym_of_index [Finite S] [IsSimpleGroup S] (L : Subgroup S)
    (hne : L ≠ ⊤) (hindex : L.index ≤ d) : EmbedsSym d S := by
  classical
  let := Fintype.ofFinite (S ⧸ L)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := S ⧸ L) (β := Fin d) (by simpa [L.index_eq_card, Nat.card_eq_fintype_card] using hindex)
  have hcore : L.normalCore = ⊥ :=
    L.normalCore_normal.eq_bot_or_eq_top.resolve_right fun h =>
      hne (top_unique (h ▸ L.normalCore_le))
  let φ := MulAction.toPermHom S (S ⧸ L)
  have hinj : Function.Injective φ := φ.ker_eq_bot_iff.mp (L.normalCore_eq_ker.symm.trans hcore)
  exact ⟨(Equiv.Perm.viaEmbeddingHom e).comp φ,
    (Equiv.Perm.viaEmbeddingHom_injective e).comp hinj⟩

/-- Choose a smallest subgroup still mapping onto the simple section.
A moved point then has stabilizer with proper image, of index at most the
size of its orbit. This also handles the empty and singleton domains. -/
theorem IsSection.embedsSym_perm {X : Type*} [Finite X] [IsSimpleGroup S]
    (hs : IsSection (Equiv.Perm X) S) (hd : Nat.card X ≤ d) : EmbedsSym d S := by
  classical
  let : Finite (Subgroup (Equiv.Perm X)) :=
    Finite.of_injective (fun K : Subgroup (Equiv.Perm X) => (K : Set (Equiv.Perm X))) SetLike.coe_injective
  let U := {K : Subgroup (Equiv.Perm X) | ∃ p : K →* S, Function.Surjective p}
  obtain ⟨K, ⟨p, hp⟩, hmin⟩ := (Set.toFinite U).exists_minimal hs
  let : Finite S := Finite.of_surjective p hp
  obtain ⟨s, hs⟩ := exists_ne (1 : S)
  obtain ⟨g, rfl⟩ := hp s
  have hmove : ∃ x : X, (g : Equiv.Perm X) x ≠ x := by
    by_contra! h
    exact hs ((congrArg p (Subtype.ext (Equiv.Perm.ext h) : g = 1)).trans p.map_one)
  obtain ⟨x, hx⟩ := hmove
  let L := MulAction.stabilizer K x
  have hproper : L.map p ≠ ⊤ := by
    intro heq
    have hsur : Function.Surjective (p.comp L.subtype) := by
      intro y
      have hy : y ∈ L.map p := heq.symm ▸ Subgroup.mem_top y
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨⟨z, hz⟩, rfl⟩
    let e := L.equivMapOfInjective K.subtype K.subtype_injective
    have hk : K ≤ L.map K.subtype :=
      hmin ⟨(p.comp L.subtype).comp e.symm.toMonoidHom, hsur.comp e.symm.surjective⟩ (Subgroup.map_subtype_le L)
    have hg : g ∈ L := (Subgroup.mem_map_iff_mem K.subtype_injective).mp (hk g.2)
    exact hx hg
  apply embedsSym_of_index _ hproper
  have hle : L.index ≤ Nat.card X := by
    rw [show L = MulAction.stabilizer K x from rfl, MulAction.index_stabilizer]
    exact Set.ncard_le_card _
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero L.index_ne_zero_of_finite)
    (L.index_map_dvd hp)).trans (hle.trans hd)

/-- Finite groups with every simple section embedding in the indicated
symmetric group. -/
def GammaHat (d : ℕ) (G : Type*) [Group G] : Prop :=
  Finite G ∧ ∀ (S : Type) [Group S] [IsSimpleGroup S], IsSection G S → EmbedsSym d S

/-- The variant that tests only nonabelian simple sections. -/
def Gamma (d : ℕ) (G : Type*) [Group G] : Prop :=
  Finite G ∧ ∀ (S : Type) [Group S] [IsSimpleGroup S], IsSection G S →
    ¬ IsMulCommutative S → EmbedsSym d S

namespace GammaHat

theorem gamma (h : GammaHat d G) : Gamma d G := ⟨h.1, fun S _ _ hs _ => h.2 S hs⟩

theorem of_injective (f : G →* H) (hf : Function.Injective f) (h : GammaHat d H) :
    GammaHat d G := by
  let := h.1
  exact ⟨Finite.of_injective f hf, fun S _ _ hs => h.2 S (hs.along_injective f hf)⟩

theorem of_surjective (f : G →* H) (hf : Function.Surjective f) (h : GammaHat d G) :
    GammaHat d H := by
  let := h.1
  exact ⟨Finite.of_surjective f hf, fun S _ _ hs => h.2 S (hs.along_surjective f hf)⟩

theorem subgroup (h : GammaHat d G) (K : Subgroup G) : GammaHat d K :=
  of_injective K.subtype K.subtype_injective h

theorem section_of (h : GammaHat d G) (hs : IsSection G H) : GammaHat d H := by
  obtain ⟨K, f, hf⟩ := hs
  exact of_surjective f hf (h.subgroup K)

theorem extension (f : G →* H) (hk : GammaHat d f.ker) (hh : GammaHat d H) :
    GammaHat d G := by
  let := hh.1
  refine ⟨f.finite_iff_finite_ker_range.mpr ⟨hk.1, inferInstance⟩, ?_⟩
  intro S _ _ hs
  exact (hs.simple_extension f).elim (hk.2 S) (hh.2 S)

theorem perm {X : Type*} [Fintype X] (h : Fintype.card X ≤ d) :
    GammaHat d (Equiv.Perm X) :=
  ⟨inferInstance, fun _ _ _ hs => hs.embedsSym_perm (by rwa [Nat.card_eq_fintype_card])⟩

/-- Products include the empty product and may have different groups
at each coordinate. -/
theorem pi {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, Group (A i)]
    (h : ∀ i, GammaHat d (A i)) : GammaHat d (∀ i, A i) := by
  have : ∀ i, Finite (A i) := fun i => (h i).1
  refine ⟨inferInstance, ?_⟩
  intro S _ _ hs
  obtain ⟨i, _, hsec⟩ := IsSection.simple_family Set.univ (Set.finite_univ)
    (Pi.evalMonoidHom A) (fun _ _ he => funext fun i => he i (Set.mem_univ i)) hs
  exact (h i).2 S hsec

end GammaHat

namespace Gamma

theorem of_injective (f : G →* H) (hf : Function.Injective f) (h : Gamma d H) :
    Gamma d G := by
  let := h.1
  exact ⟨Finite.of_injective f hf, fun S _ _ hs => h.2 S (hs.along_injective f hf)⟩

theorem of_surjective (f : G →* H) (hf : Function.Surjective f) (h : Gamma d G) :
    Gamma d H := by
  let := h.1
  exact ⟨Finite.of_surjective f hf, fun S _ _ hs => h.2 S (hs.along_surjective f hf)⟩

theorem subgroup (h : Gamma d G) (K : Subgroup G) : Gamma d K :=
  of_injective K.subtype K.subtype_injective h

theorem section_of (h : Gamma d G) (hs : IsSection G H) : Gamma d H := by
  obtain ⟨K, f, hf⟩ := hs
  exact of_surjective f hf (h.subgroup K)

theorem extension (f : G →* H) (hk : Gamma d f.ker) (hh : Gamma d H) : Gamma d G := by
  let := hh.1
  refine ⟨f.finite_iff_finite_ker_range.mpr ⟨hk.1, inferInstance⟩, ?_⟩
  intro S _ _ hs
  exact (hs.simple_extension f).elim (hk.2 S) (hh.2 S)

/-- Products include the empty product and may have different groups
at each coordinate. -/
theorem pi {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, Group (A i)]
    (h : ∀ i, Gamma d (A i)) : Gamma d (∀ i, A i) := by
  have : ∀ i, Finite (A i) := fun i => (h i).1
  refine ⟨inferInstance, ?_⟩
  intro S _ _ hs
  obtain ⟨i, _, hsec⟩ := IsSection.simple_family Set.univ (Set.finite_univ)
    (Pi.evalMonoidHom A) (fun _ _ he => funext fun i => he i (Set.mem_univ i)) hs
  exact (h i).2 S hsec

end Gamma


theorem EmbedsSym.gammaHat (h : EmbedsSym d G) : GammaHat d G := by
  obtain ⟨f, hf⟩ := h
  exact GammaHat.of_injective f hf (GammaHat.perm (by simp))

theorem GammaHat.of_subsingleton [Subsingleton G] : GammaHat d G :=
  EmbedsSym.gammaHat ⟨1, fun _ _ _ => Subsingleton.elim _ _⟩

theorem Gamma.of_comm [Finite G] [IsMulCommutative G] : Gamma d G := by
  refine ⟨inferInstance, ?_⟩
  rintro S _ _ ⟨K, p, hp⟩ hn
  exact (hn hp.isMulCommutative).elim

/-- A fixed universe of test groups also controls simple factors from larger
universes, by transport to a small copy of the factor. -/
theorem GammaHat.simple [IsSimpleGroup G] (hg : GammaHat d G) : EmbedsSym d G := by
  have := hg.1
  let e : Shrink.{0} G ≃* G := Shrink.mulEquiv
  have := e.isSimpleGroup
  obtain ⟨p, hp⟩ := hg.2 _ (IsSection.of_surjective e.symm.toMonoidHom e.symm.surjective)
  exact ⟨p.comp e.symm.toMonoidHom, hp.comp e.symm.injective⟩

theorem Gamma.simple [IsSimpleGroup G] (hg : Gamma d G) (hn : ¬ IsMulCommutative G) :
    EmbedsSym d G := by
  have := hg.1
  let e : Shrink.{0} G ≃* G := Shrink.mulEquiv
  have := e.isSimpleGroup
  obtain ⟨p, hp⟩ := hg.2 _ (IsSection.of_surjective e.symm.toMonoidHom e.symm.surjective)
    (fun h => hn (e.isMulCommutative.mp h))
  exact ⟨p.comp e.symm.toMonoidHom, hp.comp e.symm.injective⟩

/-- A finite nontrivial group has a maximal proper normal subgroup.
Its quotient is simple, by pulling normal subgroups back. -/
theorem exists_simple_quotient (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    ∃ (N : Subgroup G) (_ : N.Normal), IsSimpleGroup (G ⧸ N) := by
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  let U := {N : Subgroup G | N.Normal ∧ N ≠ ⊤}
  obtain ⟨N, ⟨hn, hne⟩, hmax⟩ :=
    (Set.toFinite U).exists_maximal ⟨⊥, Subgroup.normal_bot, bot_ne_top⟩
  have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hne
  refine ⟨N, hn, ⟨?_⟩⟩
  intro H hH
  let q := QuotientGroup.mk' N
  have hinj := Subgroup.comap_injective (QuotientGroup.mk'_surjective N)
  by_cases htop : H.comap q = ⊤
  · exact Or.inr (hinj (htop.trans (Subgroup.comap_top q).symm))
  · have hle : N ≤ H.comap q := (QuotientGroup.ker_mk' N).symm.le.trans (q.ker_le_comap H)
    have heq := le_antisymm (hmax ⟨hH.comap q, htop⟩ hle) hle
    exact Or.inl (hinj (heq.trans (QuotientGroup.ker_mk' N).symm))

universe u

/-- A descending composition series. Each step chooses a normal subgroup
with simple quotient. The remaining chain lies inside that subgroup. -/
inductive CompositionChain : (G : Type u) → [Group G] → Type (u + 1)
  | trivial (G : Type u) [Group G] [Subsingleton G] : CompositionChain G
  | step {G : Type u} [Group G] (N : Subgroup G) [N.Normal] [IsSimpleGroup (G ⧸ N)]
      (rest : CompositionChain N) : CompositionChain G

namespace CompositionChain

/-- Test a property at every quotient in this particular composition series. -/
def All (P : (S : Type u) → [Group S] → Prop) :
    {G : Type u} → [Group G] → CompositionChain G → Prop
  | _, _, @trivial _ _ _ => True
  | G, _, @step _ _ N _ _ rest => P (G ⧸ N) ∧ All P rest

theorem exists_for (G : Type u) [Group G] [Finite G] : Nonempty (CompositionChain G) := by
  rcases subsingleton_or_nontrivial G with ht | hn
  · exact ⟨.trivial G⟩
  · obtain ⟨N, hN, hs⟩ := exists_simple_quotient G
    have hne : N ≠ ⊤ := QuotientGroup.nontrivial_iff.mp inferInstance
    have hlt : Nat.card N < Nat.card G := by
      rw [← Subgroup.card_top (G := G)]
      exact Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hne)
    obtain ⟨rest⟩ := exists_for N
    exact ⟨.step N rest⟩
termination_by Nat.card G

/-- For *any* chosen composition series, testing its factors is equivalent
to the hereditary formulation used for the subgroup and quotient lemmas. -/
theorem gammaHat_iff {G : Type u} [Group G] (c : CompositionChain G) :
    GammaHat d G ↔ All (fun S _ => EmbedsSym d S) c := by
  induction c with
  | trivial G => exact ⟨fun _ => True.intro, fun _ => .of_subsingleton⟩
  | @step G _ N _ _ _ ih =>
    change GammaHat d G ↔ EmbedsSym d (G ⧸ N) ∧ _
    constructor
    · intro h
      exact ⟨(GammaHat.of_surjective _ (QuotientGroup.mk'_surjective N) h).simple,
        ih.mp (h.subgroup N)⟩
    · rintro ⟨h, hrest⟩
      apply GammaHat.extension (QuotientGroup.mk' N) _ h.gammaHat
      rw [QuotientGroup.ker_mk']
      exact ih.mpr hrest

theorem gamma_iff {G : Type u} [Group G] [hfin : Finite G] (c : CompositionChain G) :
    Gamma d G ↔ All (fun S _ => ¬ IsMulCommutative S → EmbedsSym d S) c := by
  revert hfin
  induction c with
  | trivial G => exact ⟨fun _ => True.intro, fun _ => GammaHat.of_subsingleton.gamma⟩
  | @step G _ N _ _ _ ih =>
    intro hfin
    change Gamma d G ↔ (¬ IsMulCommutative (G ⧸ N) → EmbedsSym d (G ⧸ N)) ∧ _
    constructor
    · intro h
      exact ⟨(Gamma.of_surjective _ (QuotientGroup.mk'_surjective N) h).simple,
        ih.mp (h.subgroup N)⟩
    · rintro ⟨h, hrest⟩
      apply Gamma.extension (QuotientGroup.mk' N)
      · rw [QuotientGroup.ker_mk']
        exact ih.mpr hrest
      · by_cases hc : IsMulCommutative (G ⧸ N)
        · exact Gamma.of_comm
        · exact (h hc).gammaHat.gamma

end CompositionChain

end GI
