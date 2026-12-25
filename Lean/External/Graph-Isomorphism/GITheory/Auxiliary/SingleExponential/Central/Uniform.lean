module

public import GITheory.Auxiliary.SingleExponential.Central.Normalized

@[expose] public section

/-!
# A common scalar for the alternating factor

Exchange any two free letters using the same spare pair as the
inverter. The exchange is even, fixes the two common letters, and
commutes with the inverter. Its lift carries the normalized generators
to one another and fixes every central element.
-/

namespace GI.Auxiliary.SingleExponential.Central

open Equiv Equiv.Perm Subgroup
open scoped commutatorElement

variable {X : Type*} [Fintype X] [DecidableEq X] {a b : X}

namespace Spare

variable (d : Spare a b) {i j : Point a b} (hne : i ≠ j)

def exchange (hne : i ≠ j) := d.double (show i.val ≠ j.val from fun h => hne (Subtype.ext h))

theorem exchange_first : (d.exchange hne).val a = a := by
  rw [exchange,double]
  exact (congrArg (swap i.val j.val) d.first).trans
    (swap_apply_of_ne_of_ne i.property.1.symm j.property.1.symm)

theorem exchange_second : (d.exchange hne).val b = b := by
  rw [exchange,double]
  exact (congrArg (swap i.val j.val) d.second).trans
    (swap_apply_of_ne_of_ne i.property.2.symm j.property.2.symm)

theorem exchange_left (hi : d.Avoids i) : (d.exchange hne).val i.val = j.val :=
  (congrArg (swap i.val j.val) (d.outside hi)).trans (swap_apply_left _ _)

theorem exchange_other {k : Point a b} (hk : d.Avoids k) (hki : k ≠ i) (hkj : k ≠ j) :
    (d.exchange hne).val k.val = k.val :=
  (congrArg (swap i.val j.val) (d.outside hk)).trans
    (swap_apply_of_ne_of_ne (fun e => hki (Subtype.ext e)) (fun e => hkj (Subtype.ext e)))

theorem preserves (hab : a ≠ b) (hi : d.Avoids i) (hj : d.Avoids j) :
    MulAut.conj (d.exchange hne) (d.double hab) = d.double hab := by
  have hl : (d.exchange hne).val d.left.val = d.right.val := by
    change swap i.val j.val (swap d.left.val d.right.val d.left.val) = _
    rw [swap_apply_left,swap_apply_of_ne_of_ne (fun e => hi.2 (Subtype.ext e.symm))
      (fun e => hj.2 (Subtype.ext e.symm))]
  have hr : (d.exchange hne).val d.right.val = d.left.val := by
    change swap i.val j.val (swap d.left.val d.right.val d.right.val) = _
    rw [swap_apply_right,swap_apply_of_ne_of_ne (fun e => hi.1 (Subtype.ext e.symm))
      (fun e => hj.1 (Subtype.ext e.symm))]
  apply Subtype.ext
  let σ := (d.exchange hne).val
  change σ * (swap a b * swap d.left.val d.right.val) * σ⁻¹ =
    swap a b * swap d.left.val d.right.val
  rw [← mul_assoc,mul_swap_eq_swap_mul σ,mul_assoc _ σ,mul_swap_eq_swap_mul σ,
    ← mul_assoc,mul_inv_cancel_right,d.exchange_first,d.exchange_second,hl,hr,
    swap_comm d.right.val d.left.val]

end Spare

namespace Normalized

variable {E G : Type*} [Group E] [Group G] {p : E →* G}
    {f : alternatingGroup X →* G} {hab : a ≠ b} {x : Point a b → E}
    (h : Normalized p f hab x) (hp : Function.Surjective p) (hc : p.ker ≤ center E)
    (hx : 9 ≤ Nat.card X)

include h hp

theorem carried (i j : Point a b) (d : Spare a b) (hi : d.Avoids i) (hj : d.Avoids j)
    (g : E) (e : MulAut.conj (p g) (f (cycle hab i)) = f (cycle hab j))
    (k : MulAut.conj (p g) (f (d.double hab)) = f (d.double hab)) :
    MulAut.conj g (x i) = x j := by
  obtain ⟨r,hr⟩ := hp (f (d.double hab))
  have hm := h.eval i d hi r (x i) hr (h.image i)
  have hv : p (MulAut.conj g (x i)) = f (cycle hab j) := by rw [conjugate,h.image,e]
  have hw : p (MulAut.conj g r) = f (d.double hab) := by rw [conjugate,hr,k]
  exact (congrArg (MulAut.conj g) hm.symm).trans
    ((map_commutatorElement _ _ _).trans (h.eval j d hj _ _ hw hv))

include hc hx

theorem replace (i j k : Point a b) (hki : k ≠ i) (hkj : k ≠ j) :
    (x i * x k)^2 = (x j * x k)^2 := by
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨d,hd⟩ := Spare.fresh hab hx [i,j,k] (by simp)
  have hi := hd i (by simp)
  have hj := hd j (by simp)
  have hk := hd k (by simp)
  obtain ⟨g,hg⟩ := hp (f (d.exchange hij))
  have hs : MulAut.conj (p g) (f (d.double hab)) = f (d.double hab) := by
    rw [hg,← conjugate,d.preserves hij hab hi hj]
  have he := h.carried hp i j d hi hj g (by
    rw [hg,← conjugate,carry hab _ (d.exchange_first hij) (d.exchange_second hij)
      (d.exchange_left hij hi)]) hs
  have hf := h.carried hp k k d hk hk g (by
    rw [hg,← conjugate,carry hab _ (d.exchange_first hij) (d.exchange_second hij)
      (d.exchange_other hij hk hki hkj)]) hs
  have hm := fixed p hc (h.pair_image i k hki.symm) g
  rw [map_pow,map_mul,he,hf] at hm
  exact hm.symm

theorem common (i j k l : Point a b) (hij : i ≠ j) (hkl : k ≠ l) :
    (x i * x j)^2 = (x k * x l)^2 := by
  obtain ⟨d,hd⟩ := Spare.fresh hab hx [i,j,k,l] (by simp)
  have hj := (hd j (by simp)).1
  have hl := (hd l (by simp)).1
  have swap_pair (y z : Point a b) (hyz : y ≠ z) : (x y*x z)^2 = (x z*x y)^2 := by
    have e := fixed p hc (h.pair_image y z hyz) (x y)⁻¹
    rw [map_pow,MulAut.conj_apply,inv_mul_cancel_left,inv_inv] at e
    exact e.symm
  rw [h.replace hp hc hx i d.left j hij.symm hj,swap_pair _ _ hj.symm,
    h.replace hp hc hx j l d.left hj.symm hl.symm,swap_pair _ _ hl,
    h.replace hp hc hx d.left k l hl hkl.symm]

end Normalized

end GI.Auxiliary.SingleExponential.Central
