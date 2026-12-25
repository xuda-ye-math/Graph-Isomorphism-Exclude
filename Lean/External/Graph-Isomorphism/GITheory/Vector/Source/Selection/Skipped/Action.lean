module

public import GITheory.Vector.Source.Selection.Skipped.Star

@[expose] public section

/-!
# The action on the selected slots

The joint image permutes factors separately in each selected layer.
The resulting permutation action descends modulo the inner product.
Its remaining kernel embeds into the product of the individual outer
automorphism groups.
-/

noncomputable section

namespace GI.Vector.Source.Selection.Series

variable {G I : Type} [Group G] [LinearOrder I] (C : Series G I) (S : Finset I)

def slotAction : C.P S →* Equiv.Perm (C.Slot S) where
  toFun g := Equiv.sigmaCongrRight fun i => Simple.factorPerm (g.val i)
  map_one' := by
    apply Equiv.ext
    rintro ⟨i,j⟩
    change Sigma.mk (β := fun i : S => Fin (C.r i)) i (Simple.factorPerm (1 : MulAut (C.M i)) j) = _
    rw [map_one]
    rfl
  map_mul' g h := by
    apply Equiv.ext
    rintro ⟨i,j⟩
    change Sigma.mk (β := fun i : S => Fin (C.r i)) i (Simple.factorPerm (g.val i * h.val i) j) = _
    rw [map_mul]
    rfl

theorem slotAction_ker (g : C.P S) :
    g ∈ (C.slotAction S).ker ↔ ∀ i : S, Simple.factorPerm (g.val i) = 1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h i
    apply Equiv.ext
    intro j
    have he := Equiv.congr_fun h ⟨i,j⟩
    exact eq_of_heq (Sigma.mk.inj he).2
  intro h
  apply Equiv.ext
  rintro ⟨i,j⟩
  exact congrArg (Sigma.mk i) (Equiv.congr_fun (h i) j)

theorem D_le_ker : C.D S ≤ (C.slotAction S).ker := by
  intro g hg
  apply (C.slotAction_ker S g).mpr
  intro i
  obtain ⟨x,hx⟩ := (C.mem_inners g.val).mp hg i
  rw [← hx,Simple.factorPerm_conj]

def quotientAction : C.P S ⧸ C.D S →* Equiv.Perm (C.Slot S) :=
  QuotientGroup.lift _ (C.slotAction S) (C.D_le_ker S)

def fixedAt (i : S) : (C.slotAction S).ker →* Simple.FixedFactors (Fin (C.r i)) (C.T i) where
  toFun g := ⟨g.val.val i,(C.slotAction_ker S g.val).mp g.property i⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def outerRead : (C.slotAction S).ker →* ∀ x : C.Slot S, Simple.Outer (C.slotType x) :=
  MonoidHom.pi fun x => (Simple.outerCoordinate x.2).comp (C.fixedAt S x.1)

theorem outerRead_ker (g : (C.slotAction S).ker) :
    C.outerRead S g = 1 ↔ g.val ∈ C.D S := by
  change _ ↔ g.val.val ∈ (C.inners S).range
  rw [C.mem_inners]
  constructor
  · exact fun h i => Simple.inner_of_coordinates (C.fixedAt S i g)
      (fun j => congrFun h ⟨i,j⟩)
  intro h
  exact funext fun x => Simple.coordinates_of_inner (C.fixedAt S x.1 g) (h x.1) x.2

def quotientProjection : (C.slotAction S).ker →* (C.quotientAction S).ker :=
  ((QuotientGroup.mk' (C.D S)).comp (C.slotAction S).ker.subtype).codRestrict _
    fun g => g.property

theorem quotientProjection_onto : Function.Surjective (C.quotientProjection S) := by
  rintro ⟨g,hg⟩
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (C.D S) g
  exact ⟨⟨y,hg⟩,rfl⟩

theorem quotientProjection_ker : (C.quotientProjection S).ker = (C.outerRead S).ker := by
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,C.outerRead_ker,Subtype.ext_iff]
  exact QuotientGroup.eq_one_iff g.val

def outerEquiv : (C.quotientAction S).ker ≃* ((C.slotAction S).ker ⧸ (C.outerRead S).ker) :=
  (QuotientGroup.quotientKerEquivOfSurjective (C.quotientProjection S)
    (C.quotientProjection_onto S)).symm.trans
      (QuotientGroup.quotientMulEquivOfEq (C.quotientProjection_ker S))

def outerEmbedding : (C.quotientAction S).ker →* ∀ x : C.Slot S, Simple.Outer (C.slotType x) :=
  (QuotientGroup.kerLift (C.outerRead S)).comp (C.outerEquiv S).toMonoidHom

theorem outerEmbedding_injective : Function.Injective (C.outerEmbedding S) :=
  (QuotientGroup.kerLift_injective (C.outerRead S)).comp (C.outerEquiv S).injective

theorem quotientAction_ker_card :
    Nat.card (C.quotientAction S).ker ≤ ∏ x : C.Slot S, Nat.card (Simple.Outer (C.slotType x)) := by
  have h := Nat.card_le_card_of_injective _ (C.outerEmbedding_injective S)
  rwa [Nat.card_pi] at h

private theorem solvable_product {J : Type} [Fintype J] (T : J → Type) [∀ j, Group (T j)]
    [∀ j, Group.IsSolvable (T j)] : Group.IsSolvable (∀ j, T j) := by
  classical
  rcases isEmpty_or_nonempty J with h | h
  · infer_instance
  let i := Classical.choice h
  let e : (∀ j, T j) ≃* T i × (∀ j : {j // j ≠ i}, T j.val) :=
    { Equiv.piSplitAt i T with map_mul' := fun _ _ => rfl }
  have := solvable_product (fun j : {j // j ≠ i} => T j.val)
  exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
termination_by Nat.card J
decreasing_by exact Finite.card_subtype_lt (not_not.mpr rfl)

theorem quotientAction_ker_solvable (outer : Simple.OuterSolvable.{0}) :
    Group.IsSolvable (C.quotientAction S).ker := by
  have (x : C.Slot S) : Group.IsSolvable (Simple.Outer (C.slotType x)) := outer _
  have := solvable_product (fun x : C.Slot S => Simple.Outer (C.slotType x))
  exact Group.isSolvable_of_isSolvable_injective (C.outerEmbedding_injective S)

end GI.Vector.Source.Selection.Series
