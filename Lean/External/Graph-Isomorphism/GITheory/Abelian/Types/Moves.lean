module

public import GITheory.Abelian.Preliminary.Moves
public import GITheory.Group.Simple.NormalImages

@[expose] public section

/-!
# Coordinate transport from the individual kernels

Conjugation transports the indicated factors as soon as it permutes
their coordinate kernels. No section of a quotient homomorphism is
needed in the permutation cover.
-/

namespace GI.Abelian.Types

theorem descend_iso {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (h : A →* C) (hf : Function.Surjective f)
    (hh : Function.Surjective h) (he : f.ker = h.ker) :
    ∃ e : B ≃* C, ∀ x, h x = e (f x) := by
  obtain ⟨t,ht⟩ := Simple.descend f hf h he.le
  have hi : Function.Injective t := by
    apply t.ker_eq_bot_iff.mp
    apply bot_unique
    intro b hb
    obtain ⟨a,rfl⟩ := hf b
    exact MonoidHom.mem_ker.mp (he.ge (MonoidHom.mem_ker.mpr
      ((ht a).symm.trans (MonoidHom.mem_ker.mp hb))))
  have ho : Function.Surjective t := by
    intro c
    obtain ⟨a,rfl⟩ := hh c
    exact ⟨_,ht a⟩
  exact ⟨MulEquiv.ofBijective t ⟨hi,ho⟩,fun x => (ht x).symm⟩

theorem moves_of_kernel {G Q I : Type*} [Group G] [Group Q] {K : I → Type}
    [∀ i, Group (K i)] (π : G →* Q) (e : π.ker ≃* (∀ i, K i))
    (h : ∀ (g : G) (i : I), ∃ j, ∀ x : π.ker,
       e x j = 1 ↔ e (MulAut.conjNormal g x) i = 1) :
    Preliminary.Moves π e := by
  classical
  let f (i : I) := (Pi.evalMonoidHom K i).comp e.toMonoidHom
  have onto (i : I) : Function.Surjective (f i) := by
    intro u
    obtain ⟨y,hy⟩ := e.surjective (Function.update 1 i u)
    exact ⟨y,(congrFun hy i).trans (Function.update_self ..)⟩
  intro g i
  obtain ⟨j,hj⟩ := h g i
  exact ⟨j,descend_iso (f j) ((f i).comp (MulAut.conjNormal g).toMonoidHom)
    (onto j) ((onto i).comp (MulAut.conjNormal g).surjective) (SetLike.ext hj)⟩

end GI.Abelian.Types
