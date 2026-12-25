module

public import GITheory.Group.Height.Outer.Geck.Weyl.Frame
public import GITheory.Group.Geck.Twist

@[expose] public section

/-!
# Diagram twists of monomial representatives

A simultaneous diagram and field automorphism carries the generating
Weyl and torus words to the words at the relabelled roots. The root
rows of the representation then determine the new Weyl permutation.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K] {j : ι}

variable [Finite K] (D : Diagram b) (τ : K ≃+* K)

theorem twist_weyl (i : b.support) (c : Kˣ) :
    D.twist τ ⟨_,weyl_mem i c⟩ =
      ⟨_,weyl_mem (D.base i) (Units.map τ.toMonoidHom c)⟩ := by
  change D.twist τ (⟨_,positive_mem i c.val⟩ * ⟨_,negative_mem i (-c.val⁻¹)⟩ *
    ⟨_,positive_mem i c.val⟩) = _
  rw [map_mul,map_mul,D.twist_positive,D.twist_negative,map_neg,map_inv₀]
  rfl

theorem twist_torus (i : b.support) (c : Kˣ) :
    D.twist τ ⟨_,torus_mem i c⟩ =
      ⟨_,torus_mem (D.base i) (Units.map τ.toMonoidHom c)⟩ := by
  change D.twist τ (⟨_,weyl_mem i c⟩ * ⟨_,weyl_mem i (-1)⟩) = _
  have he : Units.map τ.toMonoidHom (-1 : Kˣ) = -1 := by
    apply Units.ext
    change τ (-1) = -1
    rw [map_neg,map_one]
  rw [map_mul,twist_weyl,twist_weyl,he]
  rfl

theorem twist_monomial {g : group b K} (hg : g.val ∈ monomial b K) :
    (D.twist τ g).val ∈ monomial b K := by
  have he : ∃ h : g.val ∈ group b K, (D.twist τ ⟨g.val,h⟩).val ∈ monomial b K := by
    refine monomial_induction
      (p := fun g => ∃ h : g ∈ group b K, (D.twist τ ⟨g,h⟩).val ∈ monomial b K)
      ?_ ?_ ?_ ?_ ?_ hg
    · intro i c
      refine ⟨torus_mem i c,?_⟩
      rw [twist_torus]
      exact torus_mem_monomial _ _
    · intro i
      refine ⟨weyl_mem i 1,?_⟩
      rw [twist_weyl]
      exact weyl_mem_monomial _ _
    · refine ⟨(group b K).one_mem,?_⟩
      change (D.twist τ 1).val ∈ _
      rw [map_one]
      exact (monomial b K).one_mem
    · rintro x y ⟨hx,ht⟩ ⟨hy,hu⟩
      refine ⟨(group b K).mul_mem hx hy,?_⟩
      change (D.twist τ (⟨x,hx⟩ * ⟨y,hy⟩)).val ∈ _
      rw [map_mul]
      exact (monomial b K).mul_mem ht hu
    · rintro x ⟨hx,ht⟩
      refine ⟨(group b K).inv_mem hx,?_⟩
      change (D.twist τ (⟨x,hx⟩⁻¹)).val ∈ _
      rw [map_inv]
      exact (monomial b K).inv_mem ht
  exact he.choose_spec

def twistMonomial : monomial b K →* monomial b K where
  toFun g := ⟨(D.twist τ ⟨g.val,monomial_le b K g.property⟩).val,
    twist_monomial D τ g.property⟩
  map_one' := Subtype.ext (congrArg (fun x : group b K => x.val) (map_one (D.twist τ)))
  map_mul' g h := Subtype.ext (congrArg (fun x : group b K => x.val) (map_mul (D.twist τ)
    ⟨g.val,monomial_le b K g.property⟩ ⟨h.val,monomial_le b K h.property⟩))

omit [Fintype ι] [P.IsReduced] [Finite K] in
theorem action_single (i : ι) :
    D.action τ (Pi.single (.inr i) 1) = Pi.single (.inr (D.root i)) 1 := by
  funext j
  cases j with
  | inl j =>
    obtain ⟨j,rfl⟩ := D.base.surjective j
    rw [D.action_left]
    simp
  | inr j =>
    obtain ⟨j,rfl⟩ := D.root.surjective j
    rw [D.action_right]
    by_cases h : j = i
    · simp [h]
    simp [h,D.root.injective.ne h]

theorem twist_matrix (g : group b K) (i j : ι) :
    matrix (D.twist τ g).val (.inr (D.root i)) (.inr (D.root j)) =
      τ (matrix g.val (.inr i) (.inr j)) := by
  rw [matrix_apply,matrix_apply,← action_single D τ]
  change (D.twistHom τ g).val (D.action τ (Pi.single (.inr j) 1)) (.inr (D.root i)) = _
  rw [← D.twist_spec,D.action_right]

theorem twist_weylPerm (g : monomial b K) (i : ι) :
    P.weylGroupToPerm (weylHom b K (twistMonomial D τ g)) (D.root i) =
      D.root (P.weylGroupToPerm (weylHom b K g) i) := by
  let k := P.weylGroupToPerm (weylHom b K g) i
  have hn : matrix (twistMonomial D τ g).val (.inr (D.root k)) (.inr (D.root i)) ≠ 0 := by
    rw [show (twistMonomial D τ g).val =
      (D.twist τ ⟨g.val,monomial_le b K g.property⟩).val from rfl,twist_matrix]
    exact (map_ne_zero τ).mpr ((moves_of_mem g).entry_ne i)
  have he := moves_of_mem (twistMonomial D τ g) _ _ hn
  rw [weight_inr,weight_inr,P.weylGroup_apply_root] at he
  exact P.root.injective he.symm

theorem twist_diagonal {g : group b K} (hg : g.val ∈ diagonal b K) :
    (D.twist τ g).val ∈ diagonal b K := by
  let u : monomial b K := ⟨g.val,hg.1⟩
  apply (mem_diagonal_iff (twistMonomial D τ u)).mpr
  apply weylGroupToPerm_injective b
  ext i
  obtain ⟨j,rfl⟩ := D.root.surjective i
  rw [twist_weylPerm,(mem_diagonal_iff u).mp hg,map_one]
  rfl

end GI.Geck.Bruhat
end
