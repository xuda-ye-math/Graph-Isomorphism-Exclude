module

public import GIReduce.Position.Batches.Evaluation.Unit

@[expose] public section

/-!
# From kernel separation to a single mixed transporter

The preimage along the local image map retains the entire kernel of
that map. The equivalence uses an explicit invertible correction in
the reverse direction and hence also applies when both vectors vanish.
-/

noncomputable section

namespace GI.Position.Batches.Evaluation

open GI.FiniteAlgebra Module MulOpposite

variable {k E G : Type*} [Field k] [Field E] [Algebra k E] [Group G]
    {U : Type*} [AddCommGroup U] [Module k U] [Module E U] [IsScalarTower k E U]
    (T : LinearRight E G U)
    {H R : Type*} [Group H] [AddCommGroup R] [Module k R]
    (σ : LinearRight k H R) (θ : G →* H) (eval : U → (R →ₗ[k] U))
    (he : ∀ (g : G) (x : U) (b : R), eval (T.act g x) (σ.act (θ g) b) = T.act g (eval x b))
    (hs : ∀ (c : E) (x : U) (b : R), eval (c • x) b = c • eval x b)

omit [Algebra k E] [IsScalarTower k E U] in
include he in
theorem transported (g : G) (x : U) (b : R) :
    T.act g ((action σ).act (θ g) (eval x) b) = eval (T.act g x) b := by
  rw [apply_action,← he]
  exact congrArg (eval (T.act g x)) (σ.vectors.inv_act b (θ g))

omit [Algebra k E] [IsScalarTower k E U] in
include he in
theorem kernel_action (g : G) (x : U) :
    LinearMap.ker ((action σ).act (θ g) (eval x)) = LinearMap.ker (eval (T.act g x)) := by
  ext b
  rw [LinearMap.mem_ker,LinearMap.mem_ker,← transported T σ θ eval he g x b]
  exact ⟨fun h => by rw [h,map_zero], fun h => (T.bijective g).1 (h.trans (map_zero _).symm)⟩

omit [Algebra k E] [IsScalarTower k E U] in
include he in
theorem kernel_image (g : G) (x : U) :
    σ.subspaces.act (LinearMap.ker (eval x)) (θ g) = LinearMap.ker (eval (T.act g x)) := by
  rw [← kernel_action T σ θ eval he]
  ext b
  rw [LinearRight.subspaces_act,Submodule.mem_map,LinearMap.mem_ker,apply_action]
  constructor
  · rintro ⟨a,ha,rfl⟩
    have e : σ.act (θ g)⁻¹ (σ.act (θ g) a) = a := σ.vectors.act_inv a (θ g)
    rw [e]
    exact ha
  · exact fun h => ⟨_,h,σ.vectors.inv_act b (θ g)⟩

include he hs in
theorem mixed_iff (g : G) (x y : U)
    (separate : LinearMap.ker (eval (T.act g x)) = LinearMap.ker (eval y) →
      ∃ c : Eˣ, (c : E) • T.act g x = y) :
    θ g ∈ mixedSet (action σ) (Coefficients k U) (eval x) (eval y) ↔
      ∃ c : Eˣ, (c : E) • T.act g x = y := by
  constructor
  · rintro ⟨a,ha⟩
    apply separate
    exact (kernel_action T σ θ eval he g x).symm.trans
      ((kernel_post a _).symm.trans (congrArg LinearMap.ker ha))
  · rintro ⟨c,rfl⟩
    refine ⟨unit k T g c,LinearMap.ext fun b => ?_⟩
    rw [unit_apply,transported T σ θ eval he,hs]

include he hs in
theorem mixed_preimage (W : Set U)
    (stable : ∀ g x, x ∈ W → T.act g x ∈ W)
    (separate : ∀ x ∈ W, ∀ y ∈ W, LinearMap.ker (eval x) = LinearMap.ker (eval y) →
      Submodule.span E {x} = Submodule.span E {y})
    {x y : U} (hx : x ∈ W) (hy : y ∈ W) :
    θ ⁻¹' mixedSet (action σ) (Coefficients k U) (eval x) (eval y) =
      {g | ∃ c : Eˣ, (c : E) • T.act g x = y} := by
  ext g
  apply mixed_iff T σ θ eval he hs
  exact fun h => Submodule.span_singleton_eq_span_singleton.mp
    (separate _ (stable g _ hx) _ hy h)

end GI.Position.Batches.Evaluation

