module

public import GITheory.Group.Cover

@[expose] public section

/-!
# Maps on permutation covers

The graph of a map between quotients is stored as a subgroup of the product
of the two covers. Computation on that subgroup recovers the kernel,
the image, all lifts, and full preimages of subgroups in the image.
-/

namespace GI

variable {G H S : Type*} [Group G] [Group H] [Group S]

/-- Lifts of a generating set for the projection need only be supplemented
by the kernel of the projection restricted to the intended subgroup. -/
theorem generated_by_image_kernel (f : G →* H) {A B : Subgroup G}
    (h : A ≤ B) (hmap : A.map f = B.map f) : A ⊔ (B ⊓ f.ker) = B := by
  refine le_antisymm (sup_le h inf_le_left) ?_
  intro x hx
  have hm : f x ∈ A.map f := hmap.symm ▸ Subgroup.mem_map_of_mem f hx
  obtain ⟨y, hy, he⟩ := hm
  have hker : y⁻¹ * x ∈ B ⊓ f.ker := by
    refine ⟨B.mul_mem (B.inv_mem (h hy)) hx, ?_⟩
    change f (y⁻¹ * x) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  have hmul := (A ⊔ (B ⊓ f.ker)).mul_mem
    (show y ∈ A ⊔ (B ⊓ f.ker) from (show A ≤ A ⊔ (B ⊓ f.ker) from le_sup_left) hy)
    (show y⁻¹ * x ∈ A ⊔ (B ⊓ f.ker) from (show B ⊓ f.ker ≤ A ⊔ (B ⊓ f.ker) from le_sup_right) hker)
  simpa using hmul

/-- Pairs whose two maps to a common target agree. -/
def equalPairs (f : G →* S) (q : H →* S) : Subgroup (G × H) :=
  (f.comp (MonoidHom.fst G H)).eqLocus (q.comp (MonoidHom.snd G H))

theorem mem_equalPairs (f : G →* S) (q : H →* S) (p : G × H) :
    p ∈ equalPairs f q ↔ f p.1 = q p.2 := Iff.rfl

/-- Restricting the second coordinate and projecting to the first gives
a full preimage in the first cover. -/
theorem equalPairs_pull (f : G →* S) (q : H →* S) (B : Subgroup H) :
    (equalPairs f q ⊓ (⊤ : Subgroup G).prod B).map (MonoidHom.fst G H) =
      (B.map q).comap f := by
  ext x
  constructor
  · rintro ⟨p, ⟨hp, hb⟩, rfl⟩
    exact ⟨p.2, hb.2, ((mem_equalPairs f q p).mp hp).symm⟩
  · rintro ⟨y, hy, he⟩
    exact ⟨(x, y), ⟨he.symm, Subgroup.mem_top _, hy⟩, rfl⟩

/-- Dually, restricting the first coordinate gives the full preimage of
its image in the second cover. -/
theorem equalPairs_push (f : G →* S) (q : H →* S) (A : Subgroup G) :
    (equalPairs f q ⊓ A.prod ⊤).map (MonoidHom.snd G H) = (A.map f).comap q := by
  ext y
  constructor
  · rintro ⟨p, ⟨hp, ha⟩, rfl⟩
    exact ⟨p.1, ha.1, hp⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨(x, y), ⟨he, hx, Subgroup.mem_top _⟩, rfl⟩

/-- In the product action, fixing the second permutation domain pointwise
means exactly that the second coordinate is the identity. -/
theorem equalPairs_kernel (f : G →* S) (q : H →* S) :
    (equalPairs f q ⊓ (MonoidHom.snd G H).ker).map (MonoidHom.fst G H) = f.ker := by
  rw [MonoidHom.ker_snd, equalPairs_pull, Subgroup.map_bot]
  rfl

theorem equalPairs_image (f : G →* S) (q : H →* S) :
    (equalPairs f q).map (MonoidHom.snd G H) = f.range.comap q := by
  simpa [← MonoidHom.range_eq_map] using equalPairs_push f q ⊤

/-- If the first projections generate, independent corrections to the
second coordinate by its denominator suffice. -/
theorem equalPairs_generated (f : G →* S) (q : H →* S)
    (s : List (G × H)) (D : Subgroup G) (hD : D ≤ f.ker)
    (hp : ∀ p ∈ s, f p.1 = q p.2)
    (hg : listGroup (s.map Prod.fst) = ⊤) :
    listGroup s ⊔ D.prod q.ker = equalPairs f q := by
  have hs : listGroup s ≤ equalPairs f q :=
    (Subgroup.closure_le _).mpr (fun _ hx => hp _ hx)
  have hmap : (listGroup s).map (MonoidHom.fst G H) = ⊤ :=
    (listGroup_map (MonoidHom.fst G H) s).symm.trans hg
  have himage : (listGroup s).map (MonoidHom.fst G H) =
      (equalPairs f q).map (MonoidHom.fst G H) :=
    le_antisymm (Subgroup.map_mono hs) (hmap.symm ▸ le_top)
  refine le_antisymm (sup_le hs ?_) ?_
  · intro p hp
    exact (MonoidHom.mem_ker.mp (hD hp.1)).trans (MonoidHom.mem_ker.mp hp.2).symm
  · conv_lhs => rw [← generated_by_image_kernel _ hs himage]
    apply sup_le_sup_left
    intro p h
    have he : p.1 = 1 := h.2
    have hq : q p.2 = 1 := by
      rw [← (mem_equalPairs _ _ _).mp h.1, he, map_one]
    exact ⟨he.symm ▸ D.one_mem, hq⟩

/-- Explicit generators of a product of two independent subgroups. -/
def productGenerators (a : List G) (b : List H) : List (G × H) :=
  a.map (MonoidHom.inl G H) ++ b.map (MonoidHom.inr G H)

theorem listGroup_product (a : List G) (b : List H) :
    listGroup (productGenerators a b) = (listGroup a).prod (listGroup b) := by
  rw [productGenerators, listGroup_append, listGroup_map, listGroup_map]
  exact le_antisymm (sup_le (Subgroup.prod_le_iff.mp le_rfl).1
    (Subgroup.prod_le_iff.mp le_rfl).2) (Subgroup.prod_le_iff.mpr ⟨le_sup_left, le_sup_right⟩)

namespace Cover

variable {X Y : Type*} [Finite X] [Finite Y] (c : Cover X) (d : Cover Y)

/-- Input paired lifts are supplied in the order of the first generator
list. Both denominator lists are adjoined before any projections. -/
def mapGenerators (s : List (c.group × d.group)) : List (c.group × d.group) :=
  s ++ productGenerators c.relations d.relations

theorem mapGenerators_correct (φ : c.denote →* d.denote)
    (s : List (c.group × d.group))
    (hfst : s.map Prod.fst = c.generators)
    (hp : ∀ p ∈ s, φ (c.project p.1) = d.project p.2) :
    listGroup (c.mapGenerators d s) = equalPairs (φ.comp c.project) d.project := by
  rw [mapGenerators, listGroup_append, listGroup_product, c.denominator_generated,
    d.denominator_generated]
  conv_lhs => rw [← d.ker_project]
  apply equalPairs_generated _ _ _ _ _ hp (by rw [hfst, c.generated])
  intro x hx
  change φ (c.project x) = 1
  rw [show c.project x = 1 from QuotientGroup.eq_one_iff x |>.mpr hx, map_one]

theorem map_kernel (φ : c.denote →* d.denote) :
    (equalPairs (φ.comp c.project) d.project ⊓ (MonoidHom.snd c.group d.group).ker).map
      (MonoidHom.fst c.group d.group) = φ.ker.comap c.project := by
  rw [equalPairs_kernel]
  rfl

theorem map_image (φ : c.denote →* d.denote) :
    (equalPairs (φ.comp c.project) d.project).map (MonoidHom.snd c.group d.group) =
      φ.range.comap d.project := by
  rw [equalPairs_image, MonoidHom.range_comp,
    MonoidHom.range_eq_top.mpr c.project_surjective, ← MonoidHom.range_eq_map]

theorem map_pull (φ : c.denote →* d.denote) (B : Subgroup d.denote) :
    (equalPairs (φ.comp c.project) d.project ⊓
      (⊤ : Subgroup c.group).prod (B.comap d.project)).map (MonoidHom.fst c.group d.group) =
        (B.comap φ).comap c.project := by
  rw [equalPairs_pull, Subgroup.map_comap_eq_self_of_surjective d.project_surjective]
  rfl

end Cover

end GI
