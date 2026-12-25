module

public import Equivalence.Fields

@[expose] public section

/-!
# Diagram and field twists

Conjugate the permutation by the node renumbering. After a field change,
the two Steinberg maps agree on every simple generator of either sign.
This yields an isomorphism of the full fixed groups before taking any
commutators or central quotients.
-/

noncomputable section

namespace GI.Equivalence

open _root_.CFSG.Blueprint _root_.CFSG.Blueprint.Chevalley
open _root_.CFSG.LieType.Chevalley
open TauCeti

namespace Twist

variable (t : TwistTag)

def nodes : Equiv.Perm (Fin (dynkin t.tag).rank) :=
  ((renumber t.tag).symm.trans t.perm).trans (renumber t.tag)

theorem nodes_apply (i : Fin t.tag.rank) :
    nodes t (renumber t.tag i) = renumber t.tag (t.perm i) := by simp [nodes]

theorem nodes_cartan (i j : Fin (dynkin t.tag).rank) :
    (dynkin t.tag).cartanMatrix (nodes t i) (nodes t j) = (dynkin t.tag).cartanMatrix i j := by
  obtain ⟨i, rfl⟩ := (renumber t.tag).surjective i
  obtain ⟨j, rfl⟩ := (renumber t.tag).surjective j
  rw [nodes_apply, nodes_apply, cartan_renumber, cartan_renumber, TwistTag.cartan_perm]

def diagram : Geck.Diagram (base t.tag) :=
  Pin.diagram (valid t.tag) (nodes t) (nodes_cartan t)

theorem diagram_node (i : Fin t.tag.rank) :
    (diagram t).base ((numbering t.tag).node i) = (numbering t.tag).node (t.perm i) := by
  simp only [diagram, numbering, Equiv.trans_apply, Pin.diagram_simple, nodes_apply]

theorem type : Geck.TwistedType (base t.tag) t.order := by
  have h (τ : Tag) : Geck.HasCartan (base τ) (dynkin τ).cartanMatrix := by
    refine ⟨(dynkin τ).simpleSupportEquivSimplyConnectedBase (valid τ), fun i j => ?_⟩
    refine (RootPairing.algebraMap_pairingIn (datum τ) ℤ _ _).trans ?_
    simp only [DynkinType.coe_simpleSupportEquivSimplyConnectedBase]
    exact (dynkin τ).pairing_simpleIndex (valid τ) i j
  cases t with
  | D4 =>
    left
    exact ⟨by simpa only [dynkin, DynkinType.cartanMatrix_D] using! h .D4, rfl⟩
  | E6 =>
    right
    exact ⟨by simpa only [dynkin, DynkinType.cartanMatrix_E6] using! h .E6, rfl⟩

variable {K L : Type} [Field K] [Field L] (e : K ≃+* L)

def transport : adjointGroup t.tag K ≃* Geck.group (base t.tag) L :=
  (changeField _ e).trans ((numbering t.tag).adjointEquiv L)

theorem transport_x (i : Fin t.tag.rank) (a : K) :
    transport t e (xElement i a) = ⟨_, Geck.positive_mem ((numbering t.tag).node i) (e a)⟩ := by
  rw [transport, MulEquiv.trans_apply, changeField_x]
  exact Subtype.ext ((numbering t.tag).ambient_x i (e a))

theorem transport_y (i : Fin t.tag.rank) (a : K) :
    transport t e (yElement i a) = ⟨_, Geck.negative_mem ((numbering t.tag).node i) (e a)⟩ := by
  rw [transport, MulEquiv.trans_apply, changeField_y]
  exact Subtype.ext ((numbering t.tag).ambient_y i (e a))

variable [Finite L] (σ : K →+* K) (φ : L ≃+* L) (h : ∀ a, e (σ a) = φ (e a))

include h in
theorem intertwines (g : adjointGroup t.tag K) :
    transport t e (twistC t K σ g) = (diagram t).twist φ (transport t e g) := by
  have he : (transport t e).toMonoidHom.comp (twistC t K σ) =
      ((diagram t).twist φ).toMonoidHom.comp (transport t e).toMonoidHom := by
    apply adjoint_ext
    · intro i a
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, twistC_xElement, transport_x,
        Geck.Diagram.twist_positive, diagram_node, h]
    · intro i a
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, twistC_yElement, transport_y,
        Geck.Diagram.twist_negative, diagram_node, h]
  exact DFunLike.congr_fun he g

include h in
theorem map_fixed :
    ((twistC t K σ).eqLocus (MonoidHom.id _)).map (transport t e).toMonoidHom =
      (diagram t).subgroup φ := by
  ext g
  obtain ⟨g, rfl⟩ := (transport t e).surjective g
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, Geck.Diagram.subgroup,
    GI.Chevalley.fixed_iff, ← intertwines t e σ φ h, (transport t e).injective.eq_iff]
  rfl

def fixedEquiv (h : ∀ a, e (σ a) = φ (e a)) :
    twistedFixedGroup t K σ ≃* (diagram t).subgroup φ :=
  (twistedFixedGroupEquiv t K σ).trans (((transport t e).subgroupMap _).trans
    (MulEquiv.subgroupCongr (map_fixed t e σ φ h)))

end Twist

/-- The derived subgroup itself is an admissible intermediate group. -/
theorem twisted {T : Type} [Group T] {t : TwistTag} {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (h : TwistedChevalleyModel T t (p ^ m)) : Simple.DiagramExceptional.{0,0} T := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : m * t.order ≠ 0 := Nat.mul_ne_zero (by omega) (by cases t <;> decide)
  obtain ⟨K,_,_,hc,σ,hσ,⟨w⟩⟩ := h
  let L := GaloisField p (m * t.order)
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype L := Fintype.ofFinite L
  let e : K ≃+* L := FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hc, ← pow_mul]
    exact (GaloisField.card p _ hn).symm)
  let φ := iterateFrobeniusEquiv L p m
  have he (a : K) : e (σ a) = φ (e a) := by rw [hσ, map_pow, iterateFrobeniusEquiv_def]
  let f := Twist.fixedEquiv t e σ φ he
  exact ⟨_, _, _, inferInstance, inferInstance, inferInstance, datum t.tag, reduced t.tag, base t.tag,
    Twist.diagram t, p, inferInstance, m, t.order, hm, Twist.type t, _, le_rfl,
    central_cover (derivedEquiv f) w⟩

end GI.Equivalence
