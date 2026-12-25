module

public import GITheory.Group.Height.Outer.Geck.Diagram.Orbit.Product
public import GITheory.Group.Height.Outer.Geck.Positive.Orbits
public import GITheory.Group.Height.Outer.Geck.Weyl.Twist
public import Mathlib.Algebra.Field.Subfield.Basic

@[expose] public section

/-!
# Coefficients and words on a simple diagram orbit

The coefficient field is fixed by the power of the field automorphism
corresponding to one full circuit of the root orbit. Each simple root
in the orbit receives the corresponding field image of the parameter.
-/

noncomputable section

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
    {b : P.Base} {K : Type*} [Field K] [Fintype ι]
    (D : Diagram b) (σ : RingAut K) (i : b.support)

def orbitField : Subfield K :=
  ((σ ^ (orbit D i.val).card).toRingHom).eqLocusField (RingHom.id K)

theorem mem_orbitField (a : K) :
    a ∈ orbitField D σ i ↔ (σ ^ (orbit D i.val).card) a = a := Iff.rfl

def orbitUnit (a : (orbitField D σ i)ˣ) (n : ℕ) : Kˣ :=
  Units.map (σ ^ n).toMonoidHom (Units.map (orbitField D σ i).subtype.toMonoidHom a)

theorem orbitUnit_val (a : (orbitField D σ i)ˣ) (n : ℕ) :
    (orbitUnit D σ i a n).val = (σ ^ n) a.val.val := rfl

variable [P.IsReduced]

def simpleOrbit (minus : Bool) (a : orbitField D σ i) : Rep b K :=
  orbitProduct (orbit D i.val).card
    (fun n => simpleElement ((D.base ^ n) i) minus ((σ ^ n) a.val))

def orbitWeylAt (a : (orbitField D σ i)ˣ) : Rep b K :=
  orbitProduct (orbit D i.val).card
    (fun n => weyl ((D.base ^ n) i) (orbitUnit D σ i a n))

def orbitTorus (a : (orbitField D σ i)ˣ) : Rep b K :=
  orbitProduct (orbit D i.val).card
    (fun n => torus ((D.base ^ n) i) (orbitUnit D σ i a n))

def orbitWeyl (K : Type*) [Field K] (i : b.support) : Rep b K :=
  orbitProduct (orbit D i.val).card
    (fun n => weyl ((D.base ^ n) i) (1 : Kˣ))

theorem simpleOrbit_mem (minus : Bool) (a : orbitField D σ i) :
    simpleOrbit D σ i minus a ∈ group b K :=
  orbitProduct.mem _ _ _ (fun _ => simpleElement_mem _ _ _)

theorem orbitWeylAt_monomial (a : (orbitField D σ i)ˣ) :
    orbitWeylAt D σ i a ∈ monomial b K :=
  orbitProduct.mem _ _ _ (fun _ => weyl_mem_monomial _ _)

theorem orbitTorus_diagonal (a : (orbitField D σ i)ˣ) :
    orbitTorus D σ i a ∈ diagonal b K :=
  orbitProduct.mem _ _ _ (fun _ => torus_mem_diagonal _ _)

theorem orbitWeyl_monomial (K : Type*) [Field K] (i : b.support) : orbitWeyl D K i ∈ monomial b K :=
  orbitProduct.mem _ _ _ (fun _ => weyl_mem_monomial _ _)

end GI.Geck.Bruhat

end
