module

public import GITheory.Group.Height.Alignment.Links
public import GITheory.Bound.Diagonal.Minimal

@[expose] public section

/-!
# Pure lifts on each selected class

The two lists of kernels are combined before applying the perfect
image lemma. This kills all residual projections, even those on the
selected class. Hence the lift on each linked row lies in its own
supported alternating product.
-/

namespace GI.Height.Alignment.Links

open Function Subgroup GI.Faithful.Linked

variable {K I : Type} [Group K] {A : I → Type} [∀ i, Group (A i)] (L : Links K A)

def kernels : I ⊕ I → Subgroup K
  | .inl i => (L.main i).ker
  | .inr i => (L.remainder i).ker

theorem kernels_normal (a : I ⊕ I) : (L.kernels a).Normal := by
  cases a <;> exact MonoidHom.normal_ker _

def pure : Subgroup K := ⨅ i, (L.remainder i).ker

instance pure_normal : L.pure.Normal :=
  normal_iInf_normal (fun i => (L.remainder i).normal_ker)

theorem mem_pure (x : K) : x ∈ L.pure ↔ ∀ i, L.row i x ∈ L.W i := by
  simp only [pure,mem_iInf,MonoidHom.mem_ker,L.remainder_iff]

def read (i : I) : L.pure →* L.W i :=
  restrict (L.row i) (fun _ hx => (L.mem_pure _).mp hx i)

theorem read_one (i : I) (x : L.pure) : L.read i x = 1 ↔ L.main i x.val = 1 := by
  constructor
  · intro h
    change mainMap _ (L.read i x).val = 1
    rw [h,coe_one,map_one]
  intro h
  exact Subtype.ext (L.joint i _ h ((L.remainder_iff _ _).mpr (L.read i x).property))

variable {L} {i j : I}

theorem read_ker (he : (L.main i).ker = (L.main j).ker) :
    (L.read i).ker = (L.read j).ker := by
  ext x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,L.read_one,L.read_one,
    ← MonoidHom.mem_ker,← MonoidHom.mem_ker,he]

variable [Finite I]

theorem Selected.lift (h : L.Selected i) (w : L.W i) :
    ∃ x : K, L.row i x = w.val ∧ (∀ j, L.row j x ∈ L.W j) ∧
      ∀ j, (L.main j).ker ≠ (L.main i).ker → L.row j x = 1 := by
  have hm : ∀ a, L.kernels a ≤ (L.main i).ker → L.kernels a = (L.main i).ker := by
    rintro (j|j)
    · exact h.2 j
    exact fun he => (h.1 j he).elim
  have : Group.IsPerfect (innerImage (L.W i)) := (L.block i).inner_perfect
  have hs := minimal_support (L.main i) (innerImage (L.W i)) L.kernels
    (L.main_onto i) (L.block i).major L.kernels_normal hm
  obtain ⟨x,hx,hmain⟩ := hs (mem_map_of_mem (mainMap (L.W i)) w.property)
  have hk := (onClass_iff L.kernels (L.main i).ker x).mp hx
  have hr (j : I) : L.remainder j x = 1 :=
    hk (.inr j) (fun he => h.1 j he.le)
  have hw : L.row i x = w.val :=
    congrArg Subtype.val ((inner_injective (L.block i).centerless)
      (show (mainMap (L.W i)).comp (L.W i).subtype
        ⟨L.row i x,(L.remainder_iff i x).mp (hr i)⟩ = _ from hmain) :
        (⟨L.row i x,(L.remainder_iff i x).mp (hr i)⟩ : L.W i) = w)
  exact ⟨x,hw,fun j => (L.remainder_iff j x).mp (hr j),fun j he =>
    L.joint j x (hk (.inl j) he) (hr j)⟩

theorem Selected.onto (h : L.Selected i) : Surjective (L.read i) := by
  intro w
  obtain ⟨x,hx,hs,_⟩ := h.lift w
  exact ⟨⟨x,(L.mem_pure x).mpr hs⟩,Subtype.ext hx⟩

theorem Selected.link (h : L.Selected i) (he : (L.main i).ker = (L.main j).ker) :
    ∃ e : L.W i ≃* L.W j, (∀ x : L.pure, e (L.read i x) = L.read j x) ∧
      ∀ x : K, ∀ w : L.W i,
        e (MulAut.conjNormal (L.row i x) w) = MulAut.conjNormal (L.row j x) (e w) := by
  obtain ⟨f,hf⟩ := Simple.descend _ h.onto _ (read_ker he).le
  have hi : Injective f := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro w hw
    obtain ⟨x,rfl⟩ := h.onto w
    rw [MonoidHom.mem_ker,hf,← MonoidHom.mem_ker,← read_ker he] at hw
    exact mem_bot.mpr hw
  have hs : Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := (h.transfer he).onto y
    exact ⟨_,hf x⟩
  let e := MulEquiv.ofBijective f ⟨hi,hs⟩
  have ht (x : L.pure) : e (L.read i x) = L.read j x := hf x
  refine ⟨e,ht,?_⟩
  intro x w
  obtain ⟨y,rfl⟩ := h.onto w
  have hv (k : I) :
      MulAut.conjNormal (L.row k x) (L.read k y) = L.read k (MulAut.conjNormal x y) := by
    apply Subtype.ext
    change L.row k x * L.row k y.val * (L.row k x)⁻¹ = L.row k (x*y.val*x⁻¹)
    rw [map_mul,map_inv,map_mul]
  rw [hv,ht,ht,hv]

end GI.Height.Alignment.Links
