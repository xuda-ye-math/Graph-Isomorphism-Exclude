module

public import GITheory.Table.Product

@[expose] public section

/-!
# The two-coordinate group of a nonabelian orbit merge

D is a normal subgroup acting transitively on the row orbit. L is
the stabilizer of one row. A pair (h,l) is admitted precisely when
l belongs to L and l⁻¹h belongs to D. All row constraints use the
first coordinate.
-/

namespace GI.Tables.Fixed.Pair

variable {H X : Type} [Group H] (D : Subgroup H) [D.Normal] (L : Subgroup H)

def group := pairedSubgroup (QuotientGroup.mk' D) ⊤ L

theorem mem (x : H × H) : x ∈ group D L ↔ x.2 ∈ L ∧ x.2⁻¹ * x.1 ∈ D := by
  change (x.1 ∈ (⊤ : Subgroup H) ∧ x.2 ∈ L) ∧
    (QuotientGroup.mk' D) x.1 = (QuotientGroup.mk' D) x.2 ↔ _
  rw [and_iff_right (Subgroup.mem_top _),eq_comm,
    QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,QuotientGroup.eq]

def first := (MonoidHom.fst H H).comp (group D L).subtype

def second : group D L →* L :=
  ((MonoidHom.snd H H).comp (group D L).subtype).codRestrict L fun x =>
    ((mem D L _).mp x.property).1

def shift : D →* group D L :=
  ((MonoidHom.inl H H).comp D.subtype).codRestrict (group D L) fun x =>
    (mem D L _).mpr ⟨L.one_mem,by change (1 : H)⁻¹ * x.val ∈ D; simp⟩

def diagonal : L →* group D L :=
  (L.subtype.prod L.subtype).codRestrict (group D L) fun x =>
    (mem D L _).mpr ⟨x.property,by change x.val⁻¹ * x.val ∈ D; simp⟩

def difference (x : group D L) : D := ⟨x.val.2⁻¹ * x.val.1, ((mem D L _).mp x.property).2⟩

theorem decompose (x : group D L) :
    diagonal D L (second D L x) * shift D L (difference D L x) = x := by
  apply Subtype.ext
  change (x.val.2 * (x.val.2⁻¹ * x.val.1), x.val.2 * 1) = x.val
  rw [mul_inv_cancel_left,mul_one]

def generators (a : List D) (b : List L) :=
  a.map (shift D L) ++ b.map (diagonal D L)

theorem length (a : List D) (b : List L) :
    (generators D L a b).length = a.length + b.length := by
  rw [generators,List.length_append,List.length_map,List.length_map]

theorem generated (a : List D) (b : List L) (ha : listGroup a = ⊤) (hb : listGroup b = ⊤) :
    listGroup (generators D L a b) = ⊤ := by
  rw [generators,listGroup_append,listGroup_map,listGroup_map,ha,hb]
  apply top_unique
  intro x _
  rw [← decompose D L x]
  have h₁ : (⊤ : Subgroup L).map (diagonal D L) ≤
      (⊤ : Subgroup D).map (shift D L) ⊔ (⊤ : Subgroup L).map (diagonal D L) := le_sup_right
  have h₂ : (⊤ : Subgroup D).map (shift D L) ≤
      (⊤ : Subgroup D).map (shift D L) ⊔ (⊤ : Subgroup L).map (diagonal D L) := le_sup_left
  exact Subgroup.mul_mem _ (h₁ ⟨_,Subgroup.mem_top _,rfl⟩) (h₂ ⟨_,Subgroup.mem_top _,rfl⟩)

variable (τ : RightAction H X) (i : X)

theorem onto (ht : ∀ j, ∃ g ∈ D, τ.act i g = j) :
    Function.Surjective (first D (τ.stabilizer i)) := by
  intro g
  obtain ⟨y,hy,he⟩ := ht (τ.act i g)
  have hl : g * y⁻¹ ∈ τ.stabilizer i := by
    rw [τ.mem_stabilizer,τ.act_mul,← he,τ.act_inv]
  refine ⟨⟨(g,g * y⁻¹),(mem _ _ _).mpr ⟨hl,?_⟩⟩,rfl⟩
  change (g * y⁻¹)⁻¹ * g ∈ D
  rwa [mul_inv_rev,inv_inv,inv_mul_cancel_right]

end GI.Tables.Fixed.Pair
