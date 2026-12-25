module

public import GITheory.Auxiliary.SingleExponential.Central.Lift
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.GroupTheory.SemidirectProduct

@[expose] public section

/-!
# Joining lifts across perfect factors

Over a perfect source any two lifts through a central kernel agree on
commutators and hence everywhere. This forces both the commutation
required for a direct product and the equivariance required for a split
extension.
-/

namespace GI.Auxiliary.SingleExponential.Central

open Subgroup
open scoped commutatorElement

variable {E G A T I : Type*} [Group E] [Group G] [Group A] [Group T]

def Lifts (p : E →* G) (f : A →* G) : Prop := ∃ s : A →* E, p.comp s = f

theorem Lifts.pull {p : E →* G} {f : A →* G} (h : Lifts p f) (t : T →* A) :
    Lifts p (f.comp t) := by
  obtain ⟨s,rfl⟩ := h
  exact ⟨s.comp t,rfl⟩

variable (p : E →* G) (hc : p.ker ≤ center E)

include hc

theorem unique [Group.IsPerfect A] {s t : A →* E} (h : ∀ a, p (s a) = p (t a)) : s = t := by
  have he : commutator A ≤ s.eqLocus t := by
    rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    change s ⁅x,y⁆ = t ⁅x,y⁆
    rw [map_commutatorElement,map_commutatorElement,
      CentralProjection.commutator_eq p hc (h x) (h y)]
  exact MonoidHom.ext fun _ => he Group.IsPerfect.mem_commutator

theorem centralizes [Group.IsPerfect A] (s : A →* E) (y : E)
    (h : ∀ x, Commute (p y) (p (s x))) (x : A) : Commute y (s x) := by
  have e : (MulAut.conj y).toMonoidHom.comp s = s := by
    apply unique p hc
    intro a
    change p (MulAut.conj y (s a)) = _
    rw [conjugate,MulAut.conj_apply,(h a).eq,mul_inv_cancel_right]
  exact mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun e x)

theorem power [Finite I] [Group.IsPerfect T] (f : (I → T) →* G)
    (ht : ∀ g : T →* G, Lifts p g) : Lifts p f := by
  classical
  let _ := Fintype.ofFinite I
  choose s hs using fun i => ht (f.comp (MonoidHom.mulSingle (fun _ : I => T) i))
  have he (i x) : p (s i x) = f (Pi.mulSingle i x) := DFunLike.congr_fun (hs i) x
  have comm : Pairwise fun i j => ∀ x y, Commute (s i x) (s j y) := by
    intro i j hij x y
    apply centralizes p hc (s j) (s i x) _ y
    intro t
    rw [he,he]
    exact (Pi.mulSingle_commute hij x t).map f
  refine ⟨MonoidHom.noncommPiCoprod s comm,MonoidHom.pi_ext fun i x => ?_⟩
  rw [MonoidHom.comp_apply,MonoidHom.noncommPiCoprod_mulSingle,he]

theorem join {N K : Subgroup A} [N.Normal] [Group.IsPerfect N] (h : N.IsComplement' K)
    (f : A →* G) (hn : Lifts p (f.comp N.subtype)) (hk : Lifts p (f.comp K.subtype)) :
    Lifts p f := by
  obtain ⟨s,hs⟩ := hn
  obtain ⟨t,ht⟩ := hk
  have sn (n : N) : p (s n) = f n.val := DFunLike.congr_fun hs n
  have tk (k : K) : p (t k) = f k.val := DFunLike.congr_fun ht k
  let φ := N.normalizerMonoidHom.comp (inclusion
    (show K ≤ normalizer N from N.normalizer_eq_top ▸ le_top))
  have he (k : K) : s.comp (φ k).toMonoidHom = (MulAut.conj (t k)).toMonoidHom.comp s := by
    apply unique p hc
    intro n
    change p (s (φ k n)) = p (MulAut.conj (t k) (s n))
    rw [sn,conjugate,tk,sn,← conjugate]
    rfl
  let e := SemidirectProduct.mulEquivSubgroup h
  let u := SemidirectProduct.lift s t he
  refine ⟨u.comp e.symm.toMonoidHom,MonoidHom.ext fun x => ?_⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  change p (u (e.symm (e y))) = f (e y)
  rw [e.symm_apply_apply]
  change p (s y.left * t y.right) = f (y.left.val * y.right.val)
  rw [map_mul,sn,tk,map_mul]

end GI.Auxiliary.SingleExponential.Central
