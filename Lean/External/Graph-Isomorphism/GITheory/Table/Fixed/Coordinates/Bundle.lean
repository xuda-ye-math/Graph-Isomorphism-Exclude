module

public import GITheory.Group.Services.FactorList
public import Mathlib.GroupTheory.NoncommPiCoprod

@[expose] public section

/-!
# Multiplying a family of commuting copies of a simple group

A nontrivial element in the kernel forces the kernel to contain a
whole factor. Since each copy is embedded, the product map is
injective. The inverse is first used as a specification, with a
constructor for replacing it by a verified evaluation routine.
-/

namespace GI.Tables.Fixed

structure Bundle (M T : Type) [Group M] [Group T] (n : ℕ) where
  inc : Fin n → T →* M
  mono : ∀ i, Function.Injective (inc i)
  commute : Pairwise fun i j => ∀ x y, Commute (inc i x) (inc j y)
  span : ∀ D : Subgroup M, (∀ i, (inc i).range ≤ D) → D = ⊤

namespace Bundle

variable {M T : Type} [Group M] [Group T] {n : ℕ} (z : Bundle M T n)

def pack : (Fin n → T) →* M := MonoidHom.noncommPiCoprod z.inc z.commute

theorem pack_single (i : Fin n) (y : T) : z.pack (Pi.mulSingle i y) = z.inc i y :=
  MonoidHom.noncommPiCoprod_mulSingle _ _ _

theorem onto : Function.Surjective z.pack := by
  apply MonoidHom.range_eq_top.mp
  apply z.span
  rintro i _ ⟨y,rfl⟩
  exact ⟨_,z.pack_single i y⟩

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem injective : Function.Injective z.pack := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro g hg
  apply Subgroup.mem_bot.mpr
  funext i
  by_contra hn
  have h := Simple.factor_le_of_nontrivial z.pack.ker hg (i := i) hn
  have he := MonoidHom.mem_ker.mp
    (h (show Pi.mulSingle i (g i) ∈ Simple.factor T i from
      Simple.mem_factor.mpr fun _ hj => Pi.mulSingle_eq_of_ne hj _))
  rw [pack_single] at he
  exact hn (z.mono i (he.trans (map_one _).symm))

noncomputable def read : M ≃* (Fin n → T) :=
  (MulEquiv.ofBijective z.pack ⟨z.injective,z.onto⟩).symm

theorem read_pack (y : Fin n → T) : z.read (z.pack y) = y := z.read.apply_symm_apply y

theorem pack_read (x : M) : z.pack (z.read x) = x := z.read.symm_apply_apply x

theorem read_inc (i : Fin n) (x : T) : z.read (z.inc i x) = Pi.mulSingle i x := by
  rw [← pack_single,read_pack]

def computed (r : M → Fin n → T) (h : ∀ x, r x = z.read x) : M ≃* (Fin n → T) where
  toFun := r
  invFun := z.pack
  left_inv x := by rw [h,z.pack_read]
  right_inv y := by rw [h,z.read_pack]
  map_mul' x y := by rw [h,h,h,map_mul]

end Bundle

end GI.Tables.Fixed
