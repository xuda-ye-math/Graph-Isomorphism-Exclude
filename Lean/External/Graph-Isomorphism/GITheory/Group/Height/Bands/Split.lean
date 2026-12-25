module

public import GITheory.Group.Height.Bands.Definition

@[expose] public section

/-!
# Splitting a detected layer

Lift prescribed coordinates in the derived subgroup using the finite
set of distinct simple kernels. The two characteristic parts exhaust
that subgroup and the remaining direct factor is the center.
-/

namespace GI.Height

open Function Subgroup

variable {G : Type} [Group G]

def Slot (G : Type) [Group G] :=
  {K : Subgroup G // ∃ _ : K.Normal, IsSimpleGroup (G ⧸ K) ∧ Group.IsPerfect (G ⧸ K)}

namespace Slot

instance [Finite G] : Finite (Slot G) := by unfold Slot; infer_instance

def K (i : Slot G) := i.val

instance normal (i : Slot G) : i.K.Normal := i.property.choose

abbrev T (i : Slot G) := G ⧸ i.K

instance simple (i : Slot G) : IsSimpleGroup i.T := i.property.choose_spec.1
instance perfect (i : Slot G) : Group.IsPerfect i.T := i.property.choose_spec.2

def project (i : Slot G) : G →* i.T := QuotientGroup.mk' i.K

theorem onto (i : Slot G) : Surjective i.project := QuotientGroup.mk'_surjective _

theorem kernel (i : Slot G) : i.project.ker = i.K := QuotientGroup.ker_mk' _

theorem distinct : Injective (fun i : Slot G => i.project.ker) := by
  intro i j he
  change i.project.ker = j.project.ker at he
  rw [kernel,kernel] at he
  exact Subtype.ext he

theorem derived (i : Slot G) : (commutator G).map i.project = ⊤ := by
  rw [map_commutator_eq,MonoidHom.range_eq_top.mpr i.onto,← commutator_def,
    Group.IsPerfect.commutator_eq_top]

theorem lift [Finite G] (z : ∀ i : Slot G, i.T) :
    ∃ x ∈ commutator G, ∀ i : Slot G, i.project x = z i := by
  have hz : Simple.OnDiagonals (fun i : Slot G => i.project) Set.univ z := by
    intro i _ j _ e he
    have hk : i.project.ker = j.project.ker := by
      ext x
      rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← he,map_eq_one_iff e e.injective]
    obtain rfl := distinct hk
    obtain ⟨x,hx⟩ := i.onto (z i)
    rw [← hx,he]
  obtain ⟨x,hx,hu⟩ := Simple.lift_diagonal _ _ (Set.finite_univ)
    (fun i _ => i.simple) (fun i _ => i.perfect) (fun i _ => i.onto)
    (commutator G) (fun i _ => i.derived) z hz
  exact ⟨x,hx,fun i => hu i (Set.mem_univ _)⟩

def ofMap {S : Type} [Group S] [IsSimpleGroup S] [Group.IsPerfect S]
    (p : G →* S) (hp : Surjective p) : Slot G :=
  ⟨p.ker,inferInstance,by
    let e := QuotientGroup.quotientKerEquivOfSurjective p hp
    exact ⟨e.isSimpleGroup,Group.IsPerfect.ofSurjective
      (f := e.symm.toMonoidHom) e.symm.surjective⟩⟩

theorem select [Finite G] (x : G) (b : Bool) :
    ∃ y ∈ band G b, ∀ (S : Type) [Group S] [IsSimpleGroup S] [Group.IsPerfect S]
      (p : G →* S), Surjective p → late S = b → p y = p x := by
  obtain ⟨y,hy,h⟩ := lift (fun i : Slot G => if late i.T = b then i.project x else 1)
  have h' (S : Type) [Group S] [IsSimpleGroup S] [Group.IsPerfect S] (p : G →* S)
      (hp : Surjective p) : p y = if late S = b then p x else 1 := by
    let e : (ofMap p hp).T ≃* S := QuotientGroup.quotientKerEquivOfSurjective p hp
    have he := congrArg e (h (ofMap p hp))
    rw [late_congr e,apply_ite e,map_one] at he
    exact he
  exact ⟨y,⟨hy,fun S _ _ _ p hp hs => (h' S p hp).trans (ite_eq_right hs)⟩,
    fun S _ _ _ p hp hs => (h' S p hp).trans (ite_eq_left hs)⟩

end Slot

namespace Layer

variable [Finite G] (h : Layer G)

include h

theorem decompose (x : G) :
    ∃ a ∈ band G false, ∃ b ∈ band G true, ∃ z ∈ center G, a*b*z = x := by
  obtain ⟨a,ha,ha'⟩ := Slot.select x false
  obtain ⟨b,hb,hb'⟩ := Slot.select x true
  refine ⟨a,ha,b,hb,(a*b)⁻¹*x,(h.center_iff _).mpr ?_,mul_inv_cancel_left _ _⟩
  intro T _ _ _ p hp
  rw [map_mul,map_inv,map_mul]
  cases ht : late T
  · rw [ha' T p hp ht,hb.2 T p hp (by simp [ht]),mul_one,inv_mul_cancel]
  rw [hb' T p hp ht,ha.2 T p hp (by simp [ht]),one_mul,inv_mul_cancel]

theorem split : band G false ⊔ band G true = commutator G := by
  apply le_antisymm (sup_le (band_le _ _) (band_le _ _))
  intro x hx
  obtain ⟨a,ha,b,hb,z,hz,rfl⟩ := h.decompose x
  have hm := (commutator G).mul_mem ha.1 hb.1
  have he : z = 1 := mem_bot.mp (h.derived_center.le ⟨(mul_mem_cancel_left hm).mp hx,hz⟩)
  rw [he,mul_one]
  exact mem_sup_of_normal_left.mpr ⟨a,ha,b,hb,rfl⟩

theorem exhaust : band G false ⊔ band G true ⊔ center G = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a,ha,b,hb,z,hz,rfl⟩ := h.decompose x
  exact mem_sup_of_normal_right.mpr ⟨a*b,mem_sup_of_normal_left.mpr ⟨a,ha,b,hb,rfl⟩,z,hz,rfl⟩

end Layer
end GI.Height

