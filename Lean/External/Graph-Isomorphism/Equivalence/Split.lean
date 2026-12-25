module

public import Equivalence.Adjoint

@[expose] public section

/-!
# Split exceptional groups

We use Tau Ceti's integral simply connected root data, with explicit node
renumberings for G₂ and D₄. The representation is the adjoint one throughout.
-/

noncomputable section

namespace GI.Equivalence

open _root_.CFSG.Blueprint _root_.CFSG.Blueprint.Chevalley TauCeti

def dynkin : Tag → DynkinType
  | .G2 => .G2
  | .F4 => .F4
  | .D4 => .D 4
  | .E6 => .E6
  | .E7 => .E7
  | .E8 => .E8

theorem valid (τ : Tag) : (dynkin τ).Valid := by
  cases τ <;> simp only [dynkin] <;> decide

abbrev datum (τ : Tag) := (dynkin τ).simplyConnectedRootDatum (valid τ)
abbrev base (τ : Tag) := (dynkin τ).simplyConnectedBase (valid τ)

instance reduced (τ : Tag) : (datum τ).IsReduced :=
  (dynkin τ).isReduced_simplyConnectedRootDatum (valid τ)

def renumber : (τ : Tag) → Fin τ.rank ≃ Fin (dynkin τ).rank
  | .G2 => (Equiv.swap 0 1 : Equiv.Perm (Fin 2))
  | .F4 => Equiv.refl (Fin 4)
  | .D4 => (Equiv.swap 1 2 : Equiv.Perm (Fin 4))
  | .E6 => Equiv.refl (Fin 6)
  | .E7 => Equiv.refl (Fin 7)
  | .E8 => Equiv.refl (Fin 8)

theorem cartan_renumber (τ : Tag) (i j : Fin τ.rank) :
    (dynkin τ).cartanMatrix (renumber τ i) (renumber τ j) = τ.cartan j i := by
  cases τ <;> simp only [dynkin, renumber, DynkinType.cartanMatrix_G2, DynkinType.cartanMatrix_F4,
    DynkinType.cartanMatrix_D, DynkinType.cartanMatrix_E6, DynkinType.cartanMatrix_E7,
    DynkinType.cartanMatrix_E8] <;> fin_cases i <;> fin_cases j <;> rfl

def numbering (τ : Tag) : Numbering τ (base τ) where
  node := (renumber τ).trans ((dynkin τ).simpleSupportEquivSimplyConnectedBase (valid τ))
  cartan i j := by
    refine (RootPairing.algebraMap_pairingIn (datum τ) ℤ _ _).trans ?_
    simp only [Equiv.trans_apply, DynkinType.coe_simpleSupportEquivSimplyConnectedBase]
    exact ((dynkin τ).pairing_simpleIndex (valid τ) _ _).trans (cartan_renumber τ i j)

theorem has_cartan (τ : Tag) : Geck.HasCartan (base τ) τ.cartan.transpose :=
  ⟨(numbering τ).node, (numbering τ).cartan⟩

theorem split_type (τ : Tag) (h : τ ≠ .D4) : Geck.SplitType (base τ) := by
  have hi := has_cartan τ
  cases τ with
  | D4 => exact (h rfl).elim
  | G2 =>
    left
    rw [show Tag.G2.cartan.transpose = CartanMatrix.G₂ by ext i j; fin_cases i <;> fin_cases j <;> rfl] at hi
    exact hi
  | F4 =>
    right; left
    rw [show Tag.F4.cartan.transpose = CartanMatrix.F₄ by ext i j; fin_cases i <;> fin_cases j <;> rfl] at hi
    exact hi
  | E6 =>
    right; right; left
    exact ⟨(numbering .E6).node, fun i j => ((numbering .E6).cartan i j).trans
      ((cartan_renumber .E6 i j).symm.trans (congrFun (congrFun DynkinType.cartanMatrix_E6 i) j))⟩
  | E7 =>
    right; right; right; left
    exact ⟨(numbering .E7).node, fun i j => ((numbering .E7).cartan i j).trans
      ((cartan_renumber .E7 i j).symm.trans (congrFun (congrFun DynkinType.cartanMatrix_E7 i) j))⟩
  | E8 =>
    right; right; right; right
    exact ⟨(numbering .E8).node, fun i j => ((numbering .E8).cartan i j).trans
      ((cartan_renumber .E8 i j).symm.trans (congrFun (congrFun DynkinType.cartanMatrix_E8 i) j))⟩

theorem split {T : Type} [Group T] {τ : Tag} {q : ℕ} (ht : τ ≠ .D4)
    (h : UntwistedChevalleyModel T τ q) : Simple.SplitExceptional.{0,0} T := by
  obtain ⟨K, _, _, _, ⟨e⟩⟩ := h
  exact ⟨_, _, _, inferInstance, inferInstance, inferInstance, datum τ, reduced τ, base τ,
    split_type τ ht, K, inferInstance, inferInstance,
    central_cover ((numbering τ).adjointEquiv K) e⟩

end GI.Equivalence
