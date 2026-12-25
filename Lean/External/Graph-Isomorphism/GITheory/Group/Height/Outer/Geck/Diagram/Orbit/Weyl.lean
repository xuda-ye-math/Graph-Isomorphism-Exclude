module

public import GITheory.Group.Height.Outer.Geck.Diagram.Orbit.Root

@[expose] public section

/-!
# The folded Weyl representative and the torus word

Commutation at distinct positions allows every three-step Weyl word
to be collected into three orbit words. In particular the folded
representative and the torus products lie in the subgroup generated
by the two signed orbit groups.
-/

noncomputable section

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
    {b : P.Base} {K : Type*} [Field K] [Fintype ι] [P.IsReduced] {e : ℕ}
    (h : TwistedType b e) (D : Diagram b) (σ : RingAut K) (i : b.support)

theorem orbitWeylAt_one : orbitWeylAt D σ i 1 = orbitWeyl D K i := by
  simp only [orbitWeylAt,orbitUnit,map_one,orbitWeyl]

omit [P.IsReduced] in
theorem orbitUnit_neg_one (n : ℕ) : orbitUnit D σ i (-1) n = -1 := by
  apply Units.ext
  rw [orbitUnit_val,Units.val_neg,Units.val_one,Subfield.coe_neg,Subfield.coe_one,
    map_neg,map_one,Units.val_neg,Units.val_one]

theorem orbitWeyl_projection (K : Type*) [Field K] (i : b.support) :
    weylHom b K ⟨orbitWeyl D K i,orbitWeyl_monomial D K i⟩ = orbitReflection D i.val := by
  unfold orbitWeyl
  rw [orbitProduct.map_subgroup _ _ _ (fun _ => weyl_mem_monomial _ _),
    orbitReflection_eq_range]
  simp only [weylHom_weyl,orbit_base_val,orbitProduct]

include h

theorem orbitWeylAt_eq (a : (orbitField D σ i)ˣ) :
    orbitWeylAt D σ i a = simpleOrbit D σ i false a.val *
      simpleOrbit D σ i true (-a.val⁻¹) * simpleOrbit D σ i false a.val := by
  let d := (orbit D i.val).card
  let f (n : ℕ) := simpleElement ((D.base ^ n) i) false ((σ ^ n) a.val.val)
  let g (n : ℕ) := simpleElement ((D.base ^ n) i) true (-((σ ^ n) a.val.val)⁻¹)
  have hfg : ∀ m n, m < n → n < d → Commute (g m) (f n) :=
    fun _ _ hm hn => orbit_simple_commute D i h hm hn true false _ _
  have hffg : ∀ m n, m < n → n < d → Commute (f m) (f n * g n) :=
    fun _ _ hm hn => (orbit_simple_commute D i h hm hn false false _ _).mul_right
      (orbit_simple_commute D i h hm hn false true _ _)
  simp only [simpleOrbit,Subfield.coe_neg,Subfield.coe_inv,map_neg,map_inv₀]
  change orbitProduct d (fun n => f n * g n * f n) =
    orbitProduct d f * orbitProduct d g * orbitProduct d f
  rw [orbitProduct.mul d (fun n => f n * g n) f hffg,orbitProduct.mul d f g hfg]

theorem orbitTorus_eq (a : (orbitField D σ i)ˣ) :
    orbitTorus D σ i a = orbitWeylAt D σ i a * orbitWeylAt D σ i (-1) := by
  simp only [orbitTorus,torus,orbitWeylAt,orbitUnit_neg_one]
  exact orbitProduct.mul _ _ _ (fun _ _ hm hn => orbit_weyl_commute D i h hm hn _ _)

theorem orbitWeylAt_mem (A : Subgroup (Rep b K))
    (ha : ∀ s a, simpleOrbit D σ i s a ∈ A) (a : (orbitField D σ i)ˣ) :
    orbitWeylAt D σ i a ∈ A := by
  rw [orbitWeylAt_eq h]
  exact A.mul_mem (A.mul_mem (ha _ _) (ha _ _)) (ha _ _)

theorem orbitTorus_mem (A : Subgroup (Rep b K))
    (ha : ∀ s a, simpleOrbit D σ i s a ∈ A) (a : (orbitField D σ i)ˣ) :
    orbitTorus D σ i a ∈ A := by
  rw [orbitTorus_eq h]
  exact A.mul_mem (orbitWeylAt_mem h D σ i A ha _) (orbitWeylAt_mem h D σ i A ha _)

theorem orbitWeyl_mem (A : Subgroup (Rep b K))
    (ha : ∀ s a, simpleOrbit D σ i s a ∈ A) : orbitWeyl D K i ∈ A := by
  rw [← orbitWeylAt_one D σ i]
  exact orbitWeylAt_mem h D σ i A ha _

variable [Finite K]

theorem orbitWeylAt_fixed (a : (orbitField D σ i)ˣ) :
    orbitWeylAt D σ i a ∈ fixedGroup D σ :=
  orbitWeylAt_mem h D σ i _ (fun s x => simpleOrbit_fixed h D σ i s x) a

theorem orbitTorus_fixed (a : (orbitField D σ i)ˣ) :
    orbitTorus D σ i a ∈ fixedGroup D σ :=
  orbitTorus_mem h D σ i _ (fun s x => simpleOrbit_fixed h D σ i s x) a

theorem orbitWeyl_fixed : orbitWeyl D K i ∈ fixedGroup D σ :=
  orbitWeyl_mem h D σ i _ (fun s x => simpleOrbit_fixed h D σ i s x)

end GI.Geck.Bruhat

end
