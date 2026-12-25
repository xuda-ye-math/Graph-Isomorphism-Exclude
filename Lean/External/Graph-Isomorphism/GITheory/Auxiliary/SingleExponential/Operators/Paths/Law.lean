module

public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Arc

@[expose] public section

/-!
# Transport laws along walks

The algebra equation includes singular coefficients. The unit
equation also tracks the twist of the chosen lift at a product.
Both equations survive concatenation and reversal.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths

variable {F G A A' B B' C C' : Type} [Field F] [Group G]
    [Ring A] [Algebra F A] [Ring A'] [Algebra F A']
    [Ring B] [Algebra F B] [Ring B'] [Algebra F B']
    [Ring C] [Algebra F C] [Ring C'] [Algebra F C']

structure Step (F G A A' : Type) [Field F] [Ring A] [Algebra F A]
    [Ring A'] [Algebra F A'] where
  pull : A' ≃ₐ[F] A
  twist : G → Aˣ

namespace Step

def fromMotion {I : Type} {ρ : RightAction G I} {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)] (M : Motion F ρ C)
    {i j : I} {g : G} (e : ρ.act i g = j) : Step F G (C i) (C j) :=
  ⟨M.pull e,fun h => M.twist e (show ρ.act j h = _ from rfl)⟩

def mul (p : Step F G A A') (h : G) (a : Aˣ) (b : A'ˣ) :=
  a * Arc.unitMap p.pull b * p.twist h

end Step

structure Law (g : G) (p : Step F G A A') (q : Step F G B B')
    (u : Arc F G A B) (v : Arc F G A' B') : Prop where
  natural : ∀ a, u.map (p.pull a) * (u.cost false g).val =
    (u.cost false g).val * q.pull (v.map a)
  times : ∀ t h a b,
    u.out t (g*h) (p.mul h a b) = q.mul h (u.out false g a) (v.out t h b)

namespace Law

variable {g : G} {p : Step F G A A'} {q : Step F G B B'} {r : Step F G C C'}
    {u : Arc F G A B} {v : Arc F G A' B'} {u' : Arc F G B C} {v' : Arc F G B' C'}

theorem refl (g : G) (p : Step F G A A') :
    Law g p p (Arc.refl F G A) (Arc.refl F G A') where
  natural a := by change p.pull a * (1 : Aˣ).val = (1 : Aˣ).val * p.pull a; simp
  times _ _ _ _ := by simp

theorem trans (e : Law g p q u v) (f : Law g q r u' v') :
    Law g p r (u.trans u') (v.trans v') where
  natural a := by
    change u'.map (u.map (p.pull a)) * (u'.map (u.cost false g).val * (u'.cost false g).val) =
      (u'.map (u.cost false g).val * (u'.cost false g).val) * r.pull (v'.map (v.map a))
    rw [← mul_assoc,← map_mul,e.natural,map_mul,mul_assoc,f.natural,mul_assoc]
  times t h a b := by simp only [Arc.trans_out,e.times,f.times]

theorem symm (e : Law g p q u v) : Law g q p u.symm v.symm where
  natural a := by
    apply u.map.injective
    change u.map (u.map.symm (q.pull a) * u.map.symm ((u.cost false g)⁻¹).val) =
      u.map (u.map.symm ((u.cost false g)⁻¹).val * p.pull (v.map.symm a))
    rw [map_mul,map_mul,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]
    have h := e.natural (v.map.symm a)
    rw [AlgEquiv.apply_symm_apply] at h
    have t := congrArg (fun b => ((u.cost false g)⁻¹).val * b * ((u.cost false g)⁻¹).val) h
    simpa only [mul_assoc,Units.mul_inv,mul_one,Units.inv_mul_cancel_left] using t.symm
  times t h a b := by
    apply (u.out_bijective t (g*h)).injective
    rw [Arc.out_symm,e.times,Arc.out_symm,Arc.out_symm]

theorem weight (e : Law g p q u v) (t : Bool) (h : G) :
    Arc.unitMap u.map (p.twist h) * u.cost t (g*h) =
      u.cost false g * Arc.unitMap q.pull (v.cost t h) * q.twist h := by
  simpa only [Step.mul,map_one,one_mul,Arc.out_one,Arc.out] using e.times t h 1 1

end Law
end GI.Auxiliary.SingleExponential.Operators.Paths
