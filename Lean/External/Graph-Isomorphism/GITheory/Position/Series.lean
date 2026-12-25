module

public import GITheory.Position.Charge
public import GITheory.Group.Beta
public import Mathlib.GroupTheory.IsSubnormal

@[expose] public section

/-!
# Lifting an arbitrary composition series through the small-support quotient

The product counts every nonabelian factor with its multiplicity. The
argument works for every chosen chain and needs no uniqueness theorem
about the list of factors.
-/

noncomputable section
namespace GI

universe u

namespace Position

variable {S G : Type u} [Group S] [Group G] {B : Subgroup S}

theorem next_level (p : B →* G) (hp : Function.Surjective p) (N : Subgroup G) :
    let A := (N.comap p).map B.subtype
    ∃ f : A →* N, Function.Surjective f ∧ f.ker.map A.subtype = p.ker.map B.subtype := by
  let e := (N.comap p).equivMapOfInjective B.subtype B.subtype_injective
  let f := (p.subgroupComap N).comp e.symm.toMonoidHom
  refine ⟨f, (p.subgroupComap_surjective N hp).comp e.symm.surjective, ?_⟩
  apply Subgroup.ext
  intro x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := e.surjective y
    have hz : f (e z) = 1 := MonoidHom.mem_ker.mp hy
    rw [show f (e z) = p.subgroupComap N z by simp [f]] at hz
    exact ⟨z.val, MonoidHom.mem_ker.mpr (congrArg Subtype.val hz), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have he := MonoidHom.mem_ker.mp hy
    let z : N.comap p := ⟨y, Subgroup.mem_comap.mpr (he.symm ▸ N.one_mem)⟩
    refine ⟨e z, MonoidHom.mem_ker.mpr ?_, rfl⟩
    rw [show f (e z) = p.subgroupComap N z by simp [f]]
    exact Subtype.ext he

namespace Forest

variable {X ι : Type*} [Fintype X] [Fintype ι] [Finite S] {D : Slots S X} (F : Forest D ι)
  (w : ι → ℕ) {t : ℕ}

theorem telescope (hw : F.Admissible w t Subgroup.IsSubnormal) (c : CompositionChain G)
    (hs : B.IsSubnormal) (p : B →* G) (hp : Function.Surjective p)
    (hk : D.kernel t ≤ p.ker.map B.subtype) : c.beta ^ t ≤ F.capacity w B := by
  classical
  induction c generalizing B with
  | trivial G =>
    rw [CompositionChain.beta, one_pow]
    exact F.capacity_pos w B
  | @step G _ N hN hsimple rest ih =>
    let A := (N.comap p).map B.subtype
    have ha : A.IsSubnormal := (hN.comap p).isSubnormal.trans' hs
    obtain ⟨f,hf,he⟩ := next_level p hp N
    have hrec := ih ha f hf (he.symm ▸ hk)
    rw [CompositionChain.beta]
    split
    · exact hrec.trans (F.capacity_mono w (Subgroup.map_subtype_le _))
    · rename_i hn
      have := Simple.perfect_of_nonabelian hn
      let q := (QuotientGroup.mk' N).comp p
      have hker : q.ker = N.comap p := by
        ext x
        exact (QuotientGroup.eq_one_iff (N := N) (p x))
      have hsub : D.kernel t ≤ q.ker.map B.subtype :=
        hk.trans (Subgroup.map_mono (hker.symm ▸ p.ker_le_comap N))
      have cost := F.step w hw hs q ((QuotientGroup.mk'_surjective N).comp hp) hsub
      rw [hker] at cost
      rw [Nat.mul_pow]
      exact (Nat.mul_le_mul_right _ hrec).trans cost

theorem series_bound (hw : F.Admissible w t Subgroup.IsSubnormal)
    (c : CompositionChain (S ⧸ D.kernel t)) : c.beta ^ t ≤ F.capacity w ⊤ := by
  let q := (QuotientGroup.mk' (D.kernel t)).comp (⊤ : Subgroup S).subtype
  have hq : Function.Surjective q :=
    (QuotientGroup.mk'_surjective _).comp Subgroup.topEquiv.surjective
  apply F.telescope w hw c Subgroup.IsSubnormal.top q hq
  intro x hx
  exact ⟨⟨x,Subgroup.mem_top x⟩, MonoidHom.mem_ker.mpr
    ((QuotientGroup.eq_one_iff (N := D.kernel t) x).mpr hx), rfl⟩

theorem basic_bound (t : ℕ) (c : CompositionChain (S ⧸ D.kernel t)) :
    c.beta ^ t ≤ ∏ i, (F.obs i).size ⊤ ^ min t (F.region i).card :=
  F.series_bound _ (F.basic_admissible t _) c

end Forest
end Position
end GI
