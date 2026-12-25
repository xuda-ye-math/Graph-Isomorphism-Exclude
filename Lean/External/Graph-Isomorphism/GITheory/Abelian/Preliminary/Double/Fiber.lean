module

public import GITheory.Abelian.Preliminary.Projections
public import GITheory.Group.Maps

@[expose] public section

/-!
# The split ordinary fiber

The two residual copies share their top. Only the kernel is doubled.
The doubled coordinate group is indexed by the two disjoint copies
of the original slots.
-/

namespace GI.Abelian.Preliminary.Double

variable {G H Q I : Type*} [Group G] [Group H] [Group Q] (π : G →* Q)

abbrev Fiber := equalPairs π π

def top : Fiber π →* Q := π.comp ((MonoidHom.fst G G).comp (Fiber π).subtype)

theorem top_left (g : Fiber π) : top π g = π g.val.1 := rfl

theorem top_right (g : Fiber π) : top π g = π g.val.2 := g.property

def left (x : (top π).ker) : π.ker := ⟨x.val.val.1,x.property⟩

def right (x : (top π).ker) : π.ker :=
  ⟨x.val.val.2,(top_right π x.val).symm.trans (MonoidHom.mem_ker.mp x.property)⟩

def join (x y : π.ker) : (top π).ker :=
  ⟨⟨(x.val,y.val),(MonoidHom.mem_ker.mp x.property).trans
    (MonoidHom.mem_ker.mp y.property).symm⟩,x.property⟩

abbrev idx : I ⊕ I → I := Sum.elim id id

variable {K : I → Type} [∀ i, Group (K i)] (e : π.ker ≃* (∀ i, K i))

def coordinates : (top π).ker ≃* (∀ j : I ⊕ I, K (idx j)) where
  toFun x
    | .inl i => e (left π x) i
    | .inr i => e (right π x) i
  invFun y := join π (e.symm fun i => y (.inl i)) (e.symm fun i => y (.inr i))
  left_inv x := by
    change join π (e.symm (e (left π x))) (e.symm (e (right π x))) = x
    rw [e.symm_apply_apply,e.symm_apply_apply]
    rfl
  right_inv y := by
    funext j
    cases j with
    | inl i =>
      exact congrFun (e.apply_symm_apply (fun i => y (.inl i))) i
    | inr i =>
      exact congrFun (e.apply_symm_apply (fun i => y (.inr i))) i
  map_mul' x y := by
    funext j
    cases j with
    | inl i => exact congrFun (map_mul e (left π x) (left π y)) i
    | inr i => exact congrFun (map_mul e (right π x) (right π y)) i

variable (θ : H →* Q) (q : H →* G) (hθ : θ = π.comp q)

def denote : Fiber θ →* Fiber π :=
  ((q.prodMap q).comp (Fiber θ).subtype).codRestrict (Fiber π) fun x => by
    have h : θ x.val.1 = θ x.val.2 := x.property
    exact (DFunLike.congr_fun hθ _).symm.trans (h.trans (DFunLike.congr_fun hθ _))

include hθ

theorem top_denote : top θ = (top π).comp (denote π θ q hθ) :=
  MonoidHom.ext fun x => DFunLike.congr_fun hθ x.val.1

theorem onto (hq : Function.Surjective q) : Function.Surjective (denote π θ q hθ) := by
  rintro ⟨⟨x,y⟩,h⟩
  obtain ⟨a,rfl⟩ := hq x
  obtain ⟨b,rfl⟩ := hq y
  exact ⟨⟨(a,b),show θ a = θ b by rw [hθ]; exact h⟩,rfl⟩

end GI.Abelian.Preliminary.Double
