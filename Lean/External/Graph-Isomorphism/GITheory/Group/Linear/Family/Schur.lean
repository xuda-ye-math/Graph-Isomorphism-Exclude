module

public import GITheory.Group.Linear.Family.Basic
public import Mathlib.RingTheory.LittleWedderburn

@[expose] public section

/-!
# Deleting an active commuting perfect factor destroys irreducibility

The centralizer ring of an irreducible finite family has no zero
divisors since each nonzero commuting operator has trivial kernel.
Wedderburn's little theorem makes it a field. Thus it cannot contain
the image of an active commuting perfect factor.
-/

namespace GI.Linear.Family

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (s : Finset ι) (f : ∀ i, G i →* (V ≃ₗ[K] V))

def centralizer : Subring (Module.End K V) :=
  Subring.centralizer {a | ∃ i ∈ s, ∃ g : G i, (f i g).toLinearMap = a}

variable {s f}

theorem Simple.no_zero (hs : Simple s f) : NoZeroDivisors (centralizer s f) := by
  constructor
  intro a b he
  have hi : Invariant s f (LinearMap.ker a.val) := by
    intro i hi g x hx
    have hm : (f i g).toLinearMap * a.val = a.val * (f i g).toLinearMap :=
      Subring.mem_centralizer_iff.mp a.property _ ⟨i,hi,g,rfl⟩
    rw [LinearMap.mem_ker] at hx ⊢
    change (a.val * (f i g).toLinearMap) x = 0
    rw [← hm,mul_apply_eq_comp,hx,map_zero]
  rcases hs _ hi with hb | ht
  · right
    apply Subtype.ext
    exact LinearMap.ext fun x => (LinearMap.ker_eq_bot.mp hb)
      ((congrArg (fun d : centralizer s f => d.val x) he).trans (map_zero _).symm)
  exact Or.inl (Subtype.ext (LinearMap.ker_eq_top.mp ht))

theorem Simple.field [Finite V] [Nontrivial V] (hs : Simple s f) :
    IsField (centralizer s f) := by
  have : Finite (Module.End K V) := Finite.of_injective
    (fun u : Module.End K V => (u : V → V)) (fun _ _ he => LinearMap.ext (congrFun he))
  have := hs.no_zero
  have := NoZeroDivisors.to_isDomain (centralizer s f)
  exact Finite.isDomain_to_isField _

theorem delete_not_simple [Finite V] [DecidableEq ι] [∀ i, Group.IsPerfect (G i)]
    (ha : Active s f) (hc : Commuting s f) {i : ι} (hi : i ∈ s) :
    ¬ Simple (s.erase i) f := by
  have := ha.nontrivial hi
  intro hs
  let C := centralizer (s.erase i) f
  have hm (g : G i) : (f i g).toLinearMap ∈ C := by
    apply Subring.mem_centralizer_iff.mpr
    rintro _ ⟨j,hj,k,rfl⟩
    obtain ⟨hne,hjs⟩ := Finset.mem_erase.mp hj
    exact LinearMap.ext (hc j hjs i hi hne k g)
  apply ha.noncommuting hi
  apply isMulCommutative_iff.mpr
  rintro ⟨_,⟨g,rfl⟩⟩ ⟨_,⟨k,rfl⟩⟩
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  exact congrArg (fun z : C => z.val) (hs.field.mul_comm ⟨_,hm g⟩ ⟨_,hm k⟩)

end GI.Linear.Family
