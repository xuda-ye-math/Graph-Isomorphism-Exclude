module

public import GITheory.Group.Height.Alignment.Assemble

@[expose] public section

/-!
# Independent copies for the local restoration

The denominator is precisely the kernel of the coordinate quotients.
The product of the quotient groups is therefore an ambient group for
the expanded restoration child. Each local group enjoys the half drop.
-/

namespace GI.Height.Alignment.Links

open Function Subgroup

variable {K I : Type} [Group K] {A : I → Type} [∀ i, Group (A i)] (L : Links K A)

open scoped Classical in
noncomputable def removed (i : I) : Subgroup (A i) :=
  if L.Selected i then L.W i else ⊥

theorem removed_of_selected {i : I} (h : L.Selected i) : L.removed i = L.W i := by
  rw [removed,ite_eq_left h]

theorem removed_of_unselected {i : I} (h : ¬ L.Selected i) : L.removed i = ⊥ := by
  rw [removed,ite_eq_right h]

instance removed_normal (i : I) : (L.removed i).Normal := by
  by_cases h : L.Selected i
  · rw [L.removed_of_selected h]
    exact (L.block i).normal
  rw [L.removed_of_unselected h]
  exact inferInstance

abbrev Child (i : I) := A i ⧸ L.removed i

noncomputable def encode : (∀ i, A i) →* ∀ i, L.Child i :=
  MonoidHom.pi fun i => (QuotientGroup.mk' (L.removed i)).comp (Pi.evalMonoidHom A i)

theorem encode_onto : Surjective L.encode := by
  intro y
  choose v hv using fun i => QuotientGroup.mk'_surjective (L.removed i) (y i)
  exact ⟨v,funext hv⟩

theorem encode_ker : L.encode.ker = L.denominator := by
  ext v
  have he : v ∈ L.encode.ker ↔ ∀ i, v i ∈ L.removed i := by
    rw [MonoidHom.mem_ker,funext_iff]
    exact forall_congr' fun _ => QuotientGroup.eq_one_iff _
  rw [he]
  constructor
  · intro hv
    refine ⟨fun i => ?_,fun i hi => mem_bot.mp ((L.removed_of_unselected hi).le (hv i))⟩
    by_cases h : L.Selected i
    · exact (L.removed_of_selected h).le (hv i)
    exact (L.removed_of_unselected h).le.trans bot_le (hv i)
  intro hv i
  by_cases h : L.Selected i
  · exact (L.removed_of_selected h).ge (hv.1 i)
  rw [hv.2 i h]
  exact (L.removed i).one_mem

noncomputable def quotientEquiv :
    (∀ i, A i) ⧸ L.denominator ≃* ∀ i, L.Child i :=
  (QuotientGroup.quotientMulEquivOfEq L.encode_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ L.encode_onto)

theorem restore_child [Finite I] {v : ∀ i, A i} (hv : v ∈ L.expanded) :
    L.encode v ∈ L.original.map L.encode ↔ v ∈ L.original := by
  refine ⟨?_,mem_map_of_mem _⟩
  rintro ⟨w,hw,he⟩
  have hd : v*w⁻¹ ∈ L.denominator := by
    rw [← L.encode_ker,MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  have hp : v*w⁻¹ ∈ L.expanded ⊓ L.denominator :=
    ⟨L.expanded.mul_mem hv (L.expanded.inv_mem (L.original_le hw)),hd⟩
  rw [L.intersection] at hp
  simpa using L.original.mul_mem hp.1 hw

variable [∀ i, Finite (A i)] {Φ : ℝ}

theorem child_cost (hc : ∀ i, (L.block i).Cost Φ) (i : I) (hn : Nontrivial (L.Child i)) :
    potential (L.Child i) + 1/64 ≤ Φ := by
  by_cases h : L.Selected i
  · let e : L.Child i ≃* A i ⧸ L.W i := QuotientGroup.quotientMulEquivOfEq (L.removed_of_selected h)
    have hh := (hc i).remainder e.injective.nontrivial
    rw [potential.congr e]
    linarith
  let e : L.Child i ≃* A i :=
    (QuotientGroup.quotientMulEquivOfEq (L.removed_of_unselected h)).trans QuotientGroup.quotientBot
  rw [potential.congr e]
  exact unselected hc h e.injective.nontrivial

theorem child_mass (i : I) : mass (L.Child i) ≤ mass (A i) :=
  mass.image _ (QuotientGroup.mk'_surjective _)

theorem sum_mass [Fintype I] : (∑ i, mass (L.Child i)) ≤ ∑ i, mass (A i) :=
  Finset.sum_le_sum (fun i _ => L.child_mass i)

theorem product_mass [Fintype I] : mass (∀ i, L.Child i) ≤ ∑ i, mass (A i) := by
  have h := mass.subdirect Finset.univ (Pi.evalMonoidHom L.Child)
    (fun v hv => funext fun i => hv i (Finset.mem_univ i))
  exact h.trans ((Finset.sum_le_sum (fun i _ => mass.mono _)).trans L.sum_mass)

end GI.Height.Alignment.Links
