module

public import GITheory.Abelian.Types.RowsQuotient

@[expose] public section

/-!
# The top kernel is exactly the product of the given factor images

The component map on tuples and the simultaneous projection to the
denoted kernel are both surjective and have equal kernels.
-/

namespace GI.Abelian.Types.Projection.Rows.Factors

variable {G Q I : Type*} [Group G] [Group Q] {H : Subgroup G}
    {p : Projection H Q} {S : p.Rows I}
    [H.Normal] {K : I → Type*} [∀ i, Group (K i)] (D : S.Factors K)

def insert : (I → H) →* D.top.ker :=
  (D.denote.comp S.separately).codRestrict D.top.ker
    (fun f => MonoidHom.mem_ker.mpr (S.separately_outer f))

theorem insert_onto : Function.Surjective D.insert := by
  intro z
  obtain ⟨u,hu⟩ := D.denote_onto z.val
  have ht : u ∈ S.outer.ker := by
    rw [MonoidHom.mem_ker,← D.top_denote,hu]
    exact z.property
  obtain ⟨f,rfl⟩ := S.separately_range.ge ht
  exact ⟨f,Subtype.ext hu⟩

theorem same_kernel : D.insert.ker = D.componentwise.ker := by
  ext f
  rw [MonoidHom.mem_ker,← Subtype.val_inj]
  change D.denote (S.separately f) = 1 ↔ _
  rw [← MonoidHom.mem_ker,D.denote_kernel,D.invisible,D.kernel_iff]

noncomputable def read : D.top.ker →* (∀ i, K i) :=
  D.insert.liftOfSurjective D.insert_onto ⟨D.componentwise,D.same_kernel.le⟩

theorem read_insert (f : I → H) : D.read (D.insert f) = D.componentwise f :=
  D.insert.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv D.insert_onto)
    ⟨D.componentwise,D.same_kernel.le⟩ f

theorem read_bijective : Function.Bijective D.read := by
  constructor
  · apply D.read.ker_eq_bot_iff.mp
    apply bot_unique
    intro z hz
    obtain ⟨f,rfl⟩ := D.insert_onto z
    rw [MonoidHom.mem_ker,D.read_insert] at hz
    exact MonoidHom.mem_ker.mp (D.same_kernel.ge hz)
  · intro k
    obtain ⟨f,rfl⟩ := D.componentwise_onto k
    exact ⟨D.insert f,D.read_insert f⟩

noncomputable def product : D.top.ker ≃* (∀ i, K i) :=
  MulEquiv.ofBijective D.read D.read_bijective

theorem product_insert (f : I → H) (i : I) : D.product (D.insert f) i = D.project i (f i) :=
  congrFun (D.read_insert f) i

def original := D.denote.comp S.together

theorem original_top (g : G) : D.top (D.original g) = p.π g := rfl

theorem constant (g : H) : (D.insert (fun _ => g)).val = D.original g.val := by
  apply congrArg D.denote
  exact S.group_ext ((p.maps_one _).mpr g.property).symm (fun _ => rfl)

end GI.Abelian.Types.Projection.Rows.Factors
