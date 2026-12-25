module

public import GITheory.Auxiliary.SingleExponential.Central.Inverter
public import GITheory.Auxiliary.SingleExponential.Central.Lift

@[expose] public section

/-!
# Normalized lifts in an arbitrary central extension

The embedding into the base group need not be surjective. All the
computations use only lifts of the indicated permutations and group words.
The formula for one generator is independent of every choice of lift
and of the spare transposition.
-/

namespace GI.Auxiliary.SingleExponential.Central

open Subgroup
open scoped commutatorElement

variable {E G X : Type*} [Group E] [Group G] [Fintype X] [DecidableEq X] {a b : X}

structure Normalized (p : E →* G) (f : alternatingGroup X →* G) (hab : a ≠ b)
    (x : Point a b → E) : Prop where
  image (i) : p (x i) = f (cycle hab i)
  power (i) : x i ^ 3 = 1
  eval (i) (d : Spare a b) (hi : d.Avoids i) (r u : E)
    (hr : p r = f (d.double hab)) (hu : p u = f (cycle hab i)) : ⁅r,u⁆ = x i

variable (p : E →* G) (hp : Function.Surjective p) (hc : p.ker ≤ center E)
    (f : alternatingGroup X →* G) (hab : a ≠ b) (hx : 9 ≤ Nat.card X)

private theorem inversion {i : Point a b} {d : Spare a b}
    (hi : d.Avoids i) {r u : E} (hr : p r = f (d.double hab)) (hu : p u = f (cycle hab i)) :
    MulAut.conj (p r) (p u) = (p u)⁻¹ := by
  rw [hr,hu,← conjugate,d.inverts hab hi,map_inv]

include hp hc hx

private theorem compare {i : Point a b} {d e : Spare a b}
    (hd : d.Avoids i) (he : e.Avoids i) {r s u v : E}
    (hr : p r = f (d.double hab)) (hs : p s = f (e.double hab))
    (hu : p u = f (cycle hab i)) (hv : p v = f (cycle hab i)) :
    ⁅r,u⁆ = ⁅s,v⁆ := by
  obtain ⟨w,hw⟩ := Spare.fresh hab hx [i,d.left,d.right,e.left,e.right] (by simp)
  obtain ⟨t,ht⟩ := hp (f (w.double hab))
  have h3 : p u ^ 3 = 1 := by rw [hu,← map_pow,cycle_cube,map_one]
  have ht' := inversion p f hab (hw i (by simp)) ht hu
  have hd' : Commute (p t) (p r) := by
    rw [ht,hr]
    exact (w.commute hab d (hw _ (by simp)) (hw _ (by simp))).map f
  have he' : Commute (p t) (p s) := by
    rw [ht,hs]
    exact (w.commute hab e (hw _ (by simp)) (hw _ (by simp))).map f
  exact (agree p hc h3 (inversion p f hab hd hr hu) ht' hd').trans
    ((agree p hc h3 (inversion p f hab he hs hu) ht' he').symm.trans
      (CentralProjection.commutator_eq p hc rfl (hu.trans hv.symm)))

theorem normalized : ∃ x, Normalized p f hab x := by
  choose d hd using fun i : Point a b => Spare.fresh hab hx [i] (by simp)
  choose u hu using fun i => hp (f (cycle hab i))
  choose r hr using fun i => hp (f ((d i).double hab))
  have h3 (i) : p (u i) ^ 3 = 1 := by rw [hu,← map_pow,cycle_cube,map_one]
  have hi (i) := inversion p f hab (hd i i (by simp)) (hr i) (hu i)
  refine ⟨fun i => ⁅r i,u i⁆,fun i => (project p (h3 i) (hi i)).trans (hu i),
    fun i => cube p hc (h3 i) (hi i),?_⟩
  exact fun i e he _ _ hs hv => compare p hp hc f hab hx he (hd i i (by simp))
    hs (hr i) hv (hu i)

namespace Normalized

variable {p f hab} {x : Point a b → E} (h : Normalized p f hab x)

include h

omit hp hx in
theorem inverted (i) (d : Spare a b) (hi : d.Avoids i) {r : E}
    (hr : p r = f (d.double hab)) : MulAut.conj r (x i) = (x i)⁻¹ := by
  have hi' := inversion p f hab hi hr (h.image i)
  have hm : p (x i) ^ 3 = 1 := by rw [← map_pow,h.power,map_one]
  simpa only [h.eval i d hi r (x i) hr (h.image i)] using
    reverse p hc hm hi' hi' (Commute.refl _)

omit hp hc hx in
theorem pair_image (i j : Point a b) (hne : i ≠ j) : p ((x i * x j)^2) = 1 := by
  rw [map_pow,map_mul,h.image,h.image,← map_mul,← map_pow,cycle_pair hab i j hne,map_one]

theorem pair (i j : Point a b) (hne : i ≠ j) : ((x i * x j)^2)^2 = 1 := by
  obtain ⟨d,hd⟩ := Spare.fresh hab hx [i,j] (by simp)
  obtain ⟨r,hr⟩ := hp (f (d.double hab))
  exact sign p hc (h.pair_image i j hne) (h.inverted hc i d (hd i (by simp)) hr)
    (h.inverted hc j d (hd j (by simp)) hr)

end Normalized

end GI.Auxiliary.SingleExponential.Central
