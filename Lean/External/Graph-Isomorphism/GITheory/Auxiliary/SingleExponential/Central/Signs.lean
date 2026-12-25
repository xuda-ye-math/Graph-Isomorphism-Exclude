module

public import GITheory.Auxiliary.SingleExponential.Central.Layer
public import GITheory.Auxiliary.SingleExponential.Central.Normalized
public import GITheory.Auxiliary.SingleExponential.Central.Presentation
public import GITheory.Auxiliary.SingleExponential.Central.Sections

@[expose] public section

/-!
# The unique section modulo signs

For a central extension of a group with a large alternating series,
kill just the elements of its kernel whose squares are one. In a field
these are precisely the signs. The target extension stays fixed during
induction, with arbitrary maps from the smaller groups in the source.
-/

namespace GI.Auxiliary.SingleExponential.Central

open Forest Subgroup

variable {E G : Type*} [Group E] [Group G] (p : E →* G)

theorem lift_series (hc : p.ker ≤ center E)
    (ht : ∀ n : ℕ, 1024 ≤ n → ∀ f : alternatingGroup (Fin n) →* G, Lifts p f)
    {A : Type} [Group A] [Finite A] (hs : Series A) (f : A →* G) : Lifts p f := by
  cases subsingleton_or_nontrivial A with
  | inl h =>
    refine ⟨1,MonoidHom.ext fun x => ?_⟩
    rw [Subsingleton.elim x 1,map_one,map_one]
  | inr h =>
    obtain ⟨L⟩ := Layer.exists_of_series hs
    have hn := power p hc ((f.comp L.N.subtype).comp L.e.symm.toMonoidHom) (ht L.n L.large)
    have : Group.IsPerfect L.N := (hs.normal L.N).perfect
    apply join p hc L.complement f
    · have he : L.e.symm.toMonoidHom.comp L.e.toMonoidHom = MonoidHom.id L.N :=
        MonoidHom.ext fun _ => L.e.symm_apply_apply _
      simpa only [MonoidHom.comp_assoc,he,MonoidHom.comp_id] using hn.pull L.e.toMonoidHom
    exact lift_series hc ht (L.series hs) (f.comp L.K.subtype)
termination_by Nat.card A
decreasing_by exact L.smaller

variable (hp : Function.Surjective p) (hc : p.ker ≤ center E)

def signs (hc : p.ker ≤ center E) : Subgroup E where
  carrier := {x | p x = 1 ∧ x^2 = 1}
  one_mem' := ⟨map_one _,one_pow _⟩
  mul_mem' := fun {x y} h k => by
    have he : Commute x y := mem_center_iff.mp (hc (MonoidHom.mem_ker.mpr k.1)) x
    exact ⟨by rw [map_mul,h.1,k.1,mul_one],by rw [he.mul_pow,h.2,k.2,mul_one]⟩
  inv_mem' := fun {x} h => ⟨by rw [map_inv,h.1,inv_one],by rw [inv_pow,h.2,inv_one]⟩

theorem signs_le : signs p hc ≤ p.ker := fun _ h => MonoidHom.mem_ker.mpr h.1

instance signs_normal : (signs p hc).Normal := normal_of_le_center ((signs_le p hc).trans hc)

def descent : E ⧸ signs p hc →* G := QuotientGroup.lift _ p (signs_le p hc)

theorem descent_center : (descent p hc).ker ≤ center (E ⧸ signs p hc) := by
  intro x hx
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (signs p hc) x
  apply mem_center_iff.mpr
  intro y
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective (signs p hc) y
  rw [← map_mul,← map_mul,mem_center_iff.mp (hc (show u ∈ p.ker from hx)) v]

include hp in
theorem lift_alternating {X : Type*} [Fintype X] [DecidableEq X] (hx : 9 ≤ Nat.card X)
    (f : alternatingGroup X →* G) : Lifts (descent p hc) f := by
  obtain ⟨a,b,hab⟩ := (Finite.one_lt_card_iff_nontrivial.mp
    (show 1 < Nat.card X by omega)).exists_pair_ne
  obtain ⟨x,hn⟩ := normalized p hp hc f hab hx
  let q := QuotientGroup.mk' (signs p hc)
  have h : Relations (fun i => q (x i)) := by
    constructor
    · intro i
      rw [← map_pow,hn.power,map_one]
    intro i j h
    rw [← map_mul,← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨hn.pair_image i j h,hn.pair hp hc hx i j h⟩
  obtain ⟨s,hs⟩ := presentation hab _ h
  refine ⟨s,hom_ext hab fun i => ?_⟩
  rw [MonoidHom.comp_apply,hs]
  exact hn.image i

theorem unique_section {G : Type} [Group G] [Finite G] (p : E →* G)
    (hp : Function.Surjective p) (hc : p.ker ≤ center E) (hs : Series G) :
    ∃! s, (descent p hc).comp s = MonoidHom.id G := by
  have h (n : ℕ) (hn : 1024 ≤ n) : 9 ≤ Nat.card (Fin n) := by rw [Nat.card_fin]; omega
  obtain ⟨s,he⟩ := lift_series _ (descent_center p hc)
    (fun n hn => lift_alternating p hp hc (h n hn)) hs (MonoidHom.id G)
  have := hs.perfect
  exact ⟨s,he,fun t ht => unique _ (descent_center p hc) (DFunLike.congr_fun (ht.trans he.symm))⟩

end GI.Auxiliary.SingleExponential.Central
