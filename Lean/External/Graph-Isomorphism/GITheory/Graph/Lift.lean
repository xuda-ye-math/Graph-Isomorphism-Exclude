module

public import GITheory.Graph.EndpointQuotient
public import GITheory.Group.Composition
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public section

/-!
# The group above the old vertex group

A lift records the old action and a flag permutation with the prescribed
first endpoints. The projection is onto when the old group preserves
degrees and incidence. Its kernel is exactly the product of the symmetric
groups of the individual flag fibers.
-/

namespace GI.Graph

variable {V : Type*} {G : SimpleGraph V} {R : Set V} {k : ℕ}
  (K : Subgroup (Equiv.Perm (explored G R k)))

/-- All compatible pairs before imposing any of the three string filters. -/
def liftGroup : Subgroup (K × Equiv.Perm (Flag G R k)) where
  carrier := {p | ∀ f, origin (p.2 f) = p.1.val (origin f)}
  one_mem' _ := rfl
  mul_mem' {p q} hp hq f := by
    change origin (p.2 (q.2 f)) = p.1.val (q.1.val (origin f))
    rw [hp, hq]
  inv_mem' {p} hp f := by
    change origin (p.2⁻¹ f) = p.1.val⁻¹ (origin f)
    apply p.1.val.injective
    rw [← hp]
    simp

/-- Forget the flag permutation. -/
def base : liftGroup K →* K :=
  (MonoidHom.fst _ _).comp (liftGroup K).subtype

def flags : liftGroup K →* Equiv.Perm (Flag G R k) :=
  (MonoidHom.snd _ _).comp (liftGroup K).subtype

variable {K}

theorem origin_flags (g : liftGroup K) (f : Flag G R k) :
    origin (flags K g f) = (base K g).val (origin f) := g.property f

theorem lift_ext {g h : liftGroup K} (hb : base K g = base K h) (hf : flags K g = flags K h) :
    g = h := Subtype.ext (Prod.ext hb hf)

/-- Transport each fiber independently, allowing the old vertex to change. -/
def transportFlags (σ : Equiv.Perm (explored G R k))
    (π : ∀ a, FlagsAt a ≃ FlagsAt (σ a)) : Equiv.Perm (Flag G R k) :=
  (Equiv.sigmaFiberEquiv origin).permCongr (Equiv.sigmaCongr σ π)

theorem transportFlags_apply (σ : Equiv.Perm (explored G R k))
    (π : ∀ a, FlagsAt a ≃ FlagsAt (σ a)) {a : explored G R k} (f : FlagsAt a) :
    transportFlags σ π f.val = (π a f).val := by
  let e := Equiv.sigmaFiberEquiv (origin (G := G) (R := R) (k := k))
  change e.permCongr (Equiv.sigmaCongr σ π) (e ⟨a, f⟩) = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

theorem origin_transportFlags (σ : Equiv.Perm (explored G R k))
    (π : ∀ a, FlagsAt a ≃ FlagsAt (σ a)) (f : Flag G R k) :
    origin (transportFlags σ π f) = σ (origin f) := by
  let t : FlagsAt (origin f) := ⟨f, rfl⟩
  rw [transportFlags_apply σ π t]
  exact (π _ t).property

def mkLift (σ : K) (π : ∀ a, FlagsAt a ≃ FlagsAt (σ.val a)) : liftGroup K :=
  ⟨(σ, transportFlags σ.val π), origin_transportFlags _ _⟩

/-- Number the flags at each vertex separately and preserve the numbers. -/
noncomputable def numberedLift [Finite V] (hK : K ≤ stageGroup G R k) (σ : K) :
    liftGroup K :=
  mkLift σ fun a =>
    (Finite.equivFin (FlagsAt a)).trans <|
      (finCongr (Preserves.flagsAt_card (hK σ.property) a).symm).trans
        (Finite.equivFin (FlagsAt (σ.val a))).symm

@[simp] theorem base_numberedLift [Finite V] (hK : K ≤ stageGroup G R k) (σ : K) :
    base K (numberedLift hK σ) = σ := rfl

theorem base_surjective [Finite V] (hK : K ≤ stageGroup G R k) :
    Function.Surjective (base K) := fun σ => ⟨numberedLift hK σ, rfl⟩

theorem ker_origin (g : (base K).ker) (f : Flag G R k) : origin (flags K g.val f) = origin f := by
  rw [origin_flags, MonoidHom.mem_ker.mp g.property]
  rfl

/-- Restrict each kernel element to each of its invariant fibers. -/
def kernelToFibers (K : Subgroup (Equiv.Perm (explored G R k))) :
    (base K).ker →* (∀ a : explored G R k, Equiv.Perm (FlagsAt a)) where
  toFun g a := (flags K g.val).subtypePerm (p := fun f => origin f = a)
    (fun f => by rw [ker_origin])
  map_one' := by
    funext a
    exact Equiv.Perm.ext fun _ => Subtype.ext rfl
  map_mul' g h := by
    funext a
    exact Equiv.Perm.ext fun _ => Subtype.ext rfl

theorem kernelToFibers_apply (g : (base K).ker) (a : explored G R k) (f : FlagsAt a) :
    (kernelToFibers K g a f).val = flags K g.val f.val := rfl

theorem kernelToFibers_bijective : Function.Bijective (kernelToFibers K) := by
  constructor
  · intro g h e
    apply Subtype.ext
    apply lift_ext
    · exact (MonoidHom.mem_ker.mp g.property).trans (MonoidHom.mem_ker.mp h.property).symm
    · apply Equiv.Perm.ext
      intro f
      let t : FlagsAt (origin f) := ⟨f, rfl⟩
      exact congrArg (fun π => (π (origin f) t).val) e
  · intro π
    let g : (base K).ker := ⟨mkLift (1 : K) π, rfl⟩
    refine ⟨g, ?_⟩
    funext a
    apply Equiv.Perm.ext
    intro f
    apply Subtype.ext
    exact transportFlags_apply 1 π f

/-- The kernel is a direct product even if some flag fibers are empty. -/
noncomputable def kernelEquiv (K : Subgroup (Equiv.Perm (explored G R k))) :
    (base K).ker ≃* (∀ a : explored G R k, Equiv.Perm (FlagsAt a)) :=
  MulEquiv.ofBijective (kernelToFibers K) kernelToFibers_bijective

/-- Every compatible permutation is a product of a fiber permutation and
the chosen lift of its action on old vertices. -/
theorem lift_factor [Finite V] (hK : K ≤ stageGroup G R k) (g : liftGroup K) :
    ∃ t : (base K).ker, g = t.val * numberedLift hK (base K g) := by
  let s := numberedLift hK (base K g)
  have h : g * s⁻¹ ∈ (base K).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    exact mul_inv_cancel _
  exact ⟨⟨_, h⟩, (inv_mul_cancel_right g s).symm⟩

/-- Lifting the old generators and adjoining any generating set for the
independent fiber permutations suffices. -/
theorem lift_generators [Finite V] (hK : K ≤ stageGroup G R k)
    (S : Set K) (T : Set (base K).ker) (hS : Subgroup.closure S = ⊤)
    (hT : Subgroup.closure T = ⊤) :
    Subgroup.closure (numberedLift hK '' S ∪ (base K).ker.subtype '' T) = ⊤ := by
  let L := Subgroup.closure (numberedLift hK '' S ∪ (base K).ker.subtype '' T)
  have hker : (base K).ker ≤ L := by
    have h : Subgroup.closure T ≤ L.comap (base K).ker.subtype :=
      (Subgroup.closure_le _).mpr fun t ht =>
        Subgroup.subset_closure (Or.inr ⟨t, ht, rfl⟩)
    rw [hT] at h
    exact fun g hg => h (Subgroup.mem_top (⟨g, hg⟩ : (base K).ker))
  have him : Subgroup.closure S ≤ L.map (base K) := by
    apply (Subgroup.closure_le _).mpr
    intro σ hσ
    exact ⟨numberedLift hK σ, Subgroup.subset_closure (Or.inl ⟨σ, hσ, rfl⟩), rfl⟩
  rw [hS] at him
  change L = ⊤
  rw [← Subgroup.comap_map_eq_self hker, top_unique him, Subgroup.comap_top]

/-- The degree bound is needed only for the new kernel. -/
theorem lift_gammaHat [Finite V] {d : ℕ} (hG : DegreeBound G d) (hK : GammaHat d K) :
    GammaHat d (liftGroup K) := by
  refine GammaHat.extension (base K) ?_ hK
  refine GammaHat.of_injective (kernelToFibers K) kernelToFibers_bijective.1 ?_
  refine GammaHat.pi (A := fun a : explored G R k => Equiv.Perm (FlagsAt a)) ?_
  intro a
  let := Fintype.ofFinite (FlagsAt a)
  exact GammaHat.perm (by simpa [Nat.card_eq_fintype_card] using flagsAt_le hG a)

theorem initial_gammaHat [Finite V] {d : ℕ} (h : R.ncard ≤ d) :
    GammaHat d (stageGroup G R 0) := by
  let := Fintype.ofFinite (explored G R 0)
  refine (GammaHat.perm ?_).subgroup _
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, explored_zero]
  exact h

end GI.Graph
