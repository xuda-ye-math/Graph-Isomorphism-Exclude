module

public import GITheory.LogSquared.Classical.Across
public import GITheory.LogSquared.Classical.Unique

@[expose] public section

/-!
# Restricting the implementation to a nondegenerate summand

Write an index as a sum of a first index and an orthogonal one. The
extended action implements the prescribed symmetry on the first part
and centralizes the second. On the whole module the two implementations
agree projectively by irreducibility, then exactly by perfection.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module GI.FiniteAlgebra

variable {U L Z Y K V W G : Type*}
    [AddCommGroup U] [AddCommGroup L] [AddCommGroup Z] [AddCommGroup Y] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Group G]
    (D : Data U Z K) (E : Data L Y K)
    (A : U → (V ≃ₗ[K] V)) (C : L → (W ≃ₗ[K] W))

structure Summand (ι : U →+ L) (p : U ≃+ U) (q : L ≃+ L) : Prop where
  phase : ∀ u v, E.phase (ι u) (ι v) = D.phase u v
  agree : ∀ u, q (ι u) = ι (p u)
  split : ∀ z, ∃ u w, z = ι u + w ∧ q w = w ∧
    ∀ v, E.phase (ι v) w = 1 ∧ E.phase w (ι v) = 1

variable {ι : U →+ L} {p : U ≃+ U} {q : L ≃+ L}

theorem acts_on (h : Summand D E ι p q) (he : E.Acts C) :
    D.Acts (fun u => C (ι u)) := by
  intro u v x
  dsimp only
  rw [he,h.phase,map_add]

theorem on_sum [Fintype U] [Nontrivial V]
    (ha : D.Acts A) (he : E.Acts C) (hc : (Fintype.card U : K) ≠ 0)
    (h : Summand D E ι p q) (R : V ≃ₗ[K] V) (S : W ≃ₗ[K] W)
    (hr : Implements A p R)
    (hs : Extends A (fun u => C (ι u)) R.toLinearMap S.toLinearMap) :
    Implements C q S := by
  have hb := D.acts_on E C h he
  have ht := D.extend_implements A _ ha hb hc R S hs p hr
  intro z x
  obtain ⟨u,w,rfl,hw,ho⟩ := h.split z
  have comm (v : U) (y : W) : C w (C (ι v) y) = C (ι v) (C w y) := by
    rw [he,he,(ho v).1,(ho v).2,add_comm w]
  have heq (y : W) : S (C w y) = C w (S y) :=
    D.extend_commutes A _ ha hb hc _ _ hs (C w).toLinearMap comm y
  have pair (v : U) (y : W) : C (ι v + w) y = C (ι v) (C w y) := by
    rw [he,(ho v).1,one_smul]
  rw [map_add,h.agree,hw,pair,pair,ht u,heq]

variable [IsAlgClosed K] [Nontrivial W] [FiniteDimensional K W] [Group.IsPerfect G]

theorem rigid (he : E.Acts C) (hs : Simple C) (δ : G → (L ≃+ L))
    (ρ σ : G →* (W ≃ₗ[K] W))
    (hr : ∀ g, Implements C (δ g) (ρ g)) (ht : ∀ g, Implements C (δ g) (σ g)) :
    ρ = σ := by
  let Q : ProjectiveRight K G W :=
    { act := fun g => ρ g⁻¹
      act_mul := fun g h => ⟨1,fun x => by simp [mul_inv_rev]⟩ }
  apply Natural.unique (Q := Q) (π := MonoidHom.id G)
  · intro g
    exact ⟨1,fun x => by simp [Q]⟩
  intro g
  obtain ⟨a,h⟩ := E.unique C he hs (δ g) _ _ (hr g) (ht g)
  exact ⟨a,fun x => by simpa only [Q,MonoidHom.id_apply,inv_inv] using h x⟩

theorem restriction [Fintype U] [Nontrivial V] [FiniteDimensional K V]
    (ha : D.Acts A) (he : E.Acts C) (hc : (Fintype.card U : K) ≠ 0)
    (hs : Simple A) (ht : Simple C)
    (π : G → (U ≃+ U)) (δ : G → (L ≃+ L)) (h : ∀ g, Summand D E ι (π g) (δ g))
    (ρ : G →* (V ≃ₗ[K] V)) (τ : G →* (W ≃ₗ[K] W))
    (hr : ∀ g, Implements A (π g) (ρ g)) (hu : ∀ g, Implements C (δ g) (τ g)) :
    ∃ T : V →ₗ[K] W, Function.Injective T ∧ Intertwines A (fun u => C (ι u)) T ∧
      ∀ g x, T (ρ g x) = τ g (T x) := by
  have hb := D.acts_on E C (h 1) he
  obtain ⟨σ,hσ⟩ := D.across A _ ha hb hc hs ρ
  have eq : τ = σ := E.rigid C he ht δ τ σ hu
    (fun g => D.on_sum E A C ha he hc (h g) _ _ (hr g) (hσ g))
  obtain ⟨T,hi,hT⟩ := D.copy A _ ha hb hc hs
  rw [eq]
  exact ⟨T,hi,hT,fun g x => (hσ g T hT x).symm⟩

end GI.LogSquared.Classical.Twist.Data
