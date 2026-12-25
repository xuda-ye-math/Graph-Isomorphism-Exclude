module

public import GITheory.Abelian.Types.Kernels

@[expose] public section

/-!
# Separating maps to a simple module

A finite-dimensional module separated by equivariant maps to one
simple module is a direct sum of copies of that module. The proof
retains ambient maps while recursively shrinking their common kernel.
-/

namespace GI.Abelian.Types.Regular

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V W : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {ρ : LinearRight F G V} {τ : LinearRight F G W}

def Separating (τ : LinearRight F G W) (ρ : LinearRight F G V) : Prop :=
  ∀ x : W, x ≠ 0 → ∃ f : W →ₗ[F] V, f x ≠ 0 ∧ ∀ g y, f (τ.act g y) = ρ.act g (f y)

variable (hs : ρ.Simple) (h : Separating τ ρ)

include hs h in
theorem select [FiniteDimensional F W] (S : Submodule F W)
    (ht : ∀ g, S.map (τ.act g) ≤ S) :
    ∃ n : ℕ, ∃ f : W →ₗ[F] (Fin n → V),
    (∀ x ∈ S, f x = 0 → x = 0) ∧
    (∀ y, ∃ x ∈ S, f x = y) ∧
    ∀ g x i, f (τ.act g x) i = ρ.act g (f x i) := by
  by_cases hz : S = ⊥
  · subst S
    exact ⟨0,0,fun _ hx _ => hx,fun _ => ⟨0,Submodule.zero_mem _,Subsingleton.elim _ _⟩,
      fun _ _ i => Fin.elim0 i⟩
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  obtain ⟨f,hf,he⟩ := h x hx'
  have htop : S.map f = ⊤ := by
    have hi (g : G) : (S.map f).map (ρ.act g) ≤ S.map f := by
      rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨_,ht g ⟨y,hy,rfl⟩,he g y⟩
    exact (hs _ hi).resolve_left fun hbot => hf (hbot.le ⟨x,hx,rfl⟩)
  have hlt : S ⊓ f.ker < S :=
    lt_of_le_of_ne inf_le_left (fun heq => hf ((heq.ge hx).2))
  have hi (g : G) : (S ⊓ f.ker).map (τ.act g) ≤ S ⊓ f.ker := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨ht g ⟨_,hy.1,rfl⟩,LinearMap.mem_ker.mpr (by
      rw [he,LinearMap.mem_ker.mp hy.2,map_zero])⟩
  obtain ⟨n,e,hi',ho,hg⟩ := select (S ⊓ f.ker) hi
  let q : W →ₗ[F] (Fin (n+1) → V) := {
    toFun x := Fin.cons (f x) (e x)
    map_add' x y := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    map_smul' c x := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  refine ⟨n+1,q,?_,?_,?_⟩
  · intro y hy hq
    have hfy : f y = 0 := by simpa [q] using congrFun hq 0
    apply hi' y ⟨hy,hfy⟩
    funext j
    simpa [q] using congrFun hq j.succ
  · intro y
    obtain ⟨z,hz,hf'⟩ := htop.ge (Submodule.mem_top (x := y 0))
    obtain ⟨t,ht',he'⟩ := ho (fun j => y j.succ - e z j)
    refine ⟨z+t,S.add_mem hz ht'.1,?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [q,hf',LinearMap.mem_ker.mp ht'.2]
    · simp [q,he']
  · intro g y i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [q,he,hg]
termination_by finrank F S
decreasing_by exact Submodule.finrank_lt_finrank_of_lt hlt

include hs h in
theorem homogeneous [FiniteDimensional F W] [Nontrivial W] :
    ∃ n : ℕ, 0 < n ∧ ∃ e : (Fin n → V) ≃ₗ[F] W,
      ∀ (g : G) x, e (fun i => ρ.act g (x i)) = τ.act g (e x) := by
  obtain ⟨n,f,hi,ho,hg⟩ := select hs h ⊤ (fun _ => le_top)
  have hfi : Function.Injective f := LinearMap.ker_eq_bot.mp
    (bot_unique fun y hy => hi y Submodule.mem_top hy)
  have hp : 0 < n := by
    by_contra! hn
    have hn' : n = 0 := by omega
    subst n
    obtain ⟨x,hx⟩ := exists_ne (0 : W)
    exact hx (hfi (Subsingleton.elim _ _))
  let e := LinearEquiv.ofBijective f ⟨hfi,fun y => (ho y).imp fun _ h => h.2⟩
  refine ⟨n,hp,e.symm,?_⟩
  intro g x
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  exact (congrArg (ρ.act g) (congrFun (e.apply_symm_apply x).symm i)).trans
    (hg g _ i).symm

end GI.Abelian.Types.Regular
