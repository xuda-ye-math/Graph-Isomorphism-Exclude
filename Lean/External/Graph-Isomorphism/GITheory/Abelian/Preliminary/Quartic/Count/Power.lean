module

public import GITheory.Abelian.Preliminary.Quartic.Count.Rank
public import GITheory.Abelian.Preliminary.Ledger
public import GITheory.Group.Semisimple.Lift

@[expose] public section

/-!
# Counting simple coordinates in a central quotient

Every perfect coordinate of a direct power has a perfect lift. The
lifts commute through a central kernel and each acts nontrivially in
any faithful representation of the ambient group.
-/

namespace GI.Abelian.Preliminary.Admissible

open GI.RadicalFree GI.Linear Subgroup Function

variable {K : Type} [Group K] [Finite K] {E : Subgroup K} {v : ℕ}
    {I T : Type} [Finite I] [Group T] [Nontrivial T] [Group.IsPerfect T]

theorem central_power (had : Admissible K v) (p : E →* (I → T))
    (ho : Surjective p) (hz : p.ker ≤ Subgroup.center E) : 2 * Nat.card I ≤ v := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨F,V,_,_,_,_,_,σ,hσ,_,hv⟩ := had
  let col := fun i : I => MonoidHom.mulSingle (fun _ : I => T) i
  have hi (i : I) : Injective (col i) :=
    LeftInverse.injective (g := fun z => z i) fun x => by simp [col]
  have hm {i j : I} (hne : i ≠ j) (x y : T) : col i x * col j y = col j y * col i x := by
    show (Pi.mulSingle i x : I → T) * Pi.mulSingle j y = Pi.mulSingle j y * Pi.mulSingle i x
    funext k
    by_cases h : k = i
    · subst k
      simp [Pi.mulSingle_eq_of_ne hne]
    simp [Pi.mulSingle_eq_of_ne h]
  let D := fun i => Classical.choice (exists_lift p ho (col i) (hi i))
  let L := fun i => (D i).L
  let f := fun i => (σ.comp E.subtype).comp (L i).subtype
  have ha : Family.Active Finset.univ f := by
    intro i _ he
    have : Nontrivial (L i) := (D i).onto.nontrivial
    obtain ⟨x,hx⟩ := exists_ne (1 : L i)
    have hinj : Injective (f i) := (hσ.comp E.subtype_injective).comp (L i).subtype_injective
    exact hx (hinj ((DFunLike.congr_fun he x).trans (map_one (f i)).symm))
  have hc : Family.Commuting Finset.univ f := by
    intro a _ b _ hne x y
    have hle := (D a).commute (D b) hz (hm hne)
    have he := mem_centralizer_iff.mp (hle x.property) y.val y.property
    have he' := congrArg (σ.comp E.subtype) he.symm
    rw [map_mul,map_mul] at he'
    exact DFunLike.congr_fun he'
  have hr := Family.active_rank V Finset.univ f ha hc
  rw [Finset.card_univ,← Nat.card_eq_fintype_card] at hr
  apply hr.trans
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Module.natCard_eq_pow_finrank (K := F)] at hv
  exact (Nat.pow_le_pow_left (show 2 ≤ Nat.card F from Finite.one_lt_card) _).trans hv

theorem quotient_power (had : Admissible K v) (e : (E ⧸ Subgroup.center E) ≃* (I → T)) :
    2 * Nat.card I ≤ v := by
  apply had.central_power (e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center E)))
    (e.surjective.comp (QuotientGroup.mk'_surjective _))
  rw [MonoidHom.ker_comp_of_injective _ _ e.injective,QuotientGroup.ker_mk']

end GI.Abelian.Preliminary.Admissible
