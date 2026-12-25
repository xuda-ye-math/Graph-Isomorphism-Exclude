module

public import GITheory.Abelian.Heavy.Normalizer.Mass
public import GITheory.Abelian.Heavy.Normalizer.Primitive
public import GITheory.Group.Height.Permutation
public import GITheory.Group.Linear.Orbit.Scan

@[expose] public section

/-!
# Outer mass from a system of primitive blocks

The normal subgroup need not act trivially on the block indices.
Its intersection with the block kernel has normal image in each
full block stabilizer image. These are the normal subgroups used to
apply the primitive estimate.
-/

namespace GI.Abelian.Heavy.Normalizer

open GI.Height GI.Linear Subgroup
open scoped GI.Linear

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {H : Subgroup (V ≃ₗ[F] V)} {t : ℕ} (B : Linear.Blocks H t)

def localMap (i : Fin t) : B.perm.ker →* (B.restrict i).range :=
  (B.restrict i).rangeRestrict.comp (inclusion (B.ker_le i))

theorem separates (x : B.perm.ker) (hx : ∀ i, localMap B i x = 1) : x = 1 :=
  B.separates x (fun i => congrArg Subtype.val (hx i))

theorem local_normal (N : Subgroup H) [N.Normal] (i : Fin t) :
    ((N.subgroupOf B.perm.ker).map (localMap B i)).Normal := by
  let D := (N ⊓ B.perm.ker).subgroupOf (B.fixer i)
  have he : (N.subgroupOf B.perm.ker).map (inclusion (B.ker_le i)) = D := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,y.property⟩
    exact fun hx => ⟨⟨x.val,hx.2⟩,hx.1,rfl⟩
  rw [localMap,← Subgroup.map_map,he]
  exact (show D.Normal from inferInstance).map _ (B.restrict i).rangeRestrict_surjective

variable [Finite V]

theorem top_cost : mass B.perm.range ≤ 256 * Nat.log 2 (Nat.card V) := by
  have h : 2 ^ t ≤ Nat.card V := by
    rw [← Fintype.card_fin t,← Finset.card_univ,← Finset.prod_const,B.card]
    exact Finset.prod_le_prod fun i _ => by
      have := B.nontrivial i
      exact Finite.one_lt_card
  have hu := mass.permutation B.perm.range
  rw [Nat.card_fin] at hu
  exact hu.trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
    (Nat.le_log_of_pow_le (by decide) h)))

variable [Finite F]

theorem block_cost {c : ℕ} (bound : Simple.OuterOrder.{0} c)
    (hp : ∀ i, Linear.Primitive (B.restrict i).range)
    (N : Subgroup H) [N.Normal] :
    mass (H ⧸ envelope N) ≤ Nat.log 2 (abelianOrder H) +
      Nat.log 2 (Nat.card V^(16+2*c)) + 256 * Nat.log 2 (Nat.card V) := by
  have := local_normal B N
  apply (mass_subdirect N B.perm (localMap B) (separates B)).trans
  refine Nat.add_le_add (Nat.add_le_add_left (Nat.log_mono_right ?_) _) (top_cost B)
  rw [B.card,← Finset.prod_pow]
  exact Finset.prod_le_prod fun i _ => primitive bound (hp i) _

theorem primitive_blocks (hi : Irreducible H.subtype) :
    ∃ t, ∃ B : Linear.Blocks H t, ∀ i, Linear.Primitive (B.restrict i).range := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite H
  have he : listGroup (Finset.univ.toList : List H) = ⊤ :=
    top_unique fun _ _ => Subgroup.subset_closure (by simp)
  let A := fun x : {x : V // x ≠ 0} =>
    (Scan.scan Finset.univ.toList x.val Finset.univ.toList (by simp) he hi x.property).system
      x.property
  obtain ⟨x,hx⟩ := OrbitBlocks.exists_primitive A hi
  exact ⟨_,(A x).B,hx⟩

theorem irreducible_cost {c : ℕ} (bound : Simple.OuterOrder.{0} c) (hi : Irreducible H.subtype)
    (N : Subgroup H) [N.Normal] :
    mass (H ⧸ envelope N) ≤ Nat.log 2 (abelianOrder H) +
      Nat.log 2 (Nat.card V^(16+2*c)) + 256 * Nat.log 2 (Nat.card V) := by
  obtain ⟨t,B,hp⟩ := primitive_blocks hi
  exact block_cost B bound hp N

end GI.Abelian.Heavy.Normalizer
