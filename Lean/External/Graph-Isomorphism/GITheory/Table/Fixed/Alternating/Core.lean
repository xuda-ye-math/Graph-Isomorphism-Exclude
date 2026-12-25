module

public import GITheory.Table.Fixed.Alternating.Large
public import GITheory.Table.Fixed.Alternating.Maximal
public import GITheory.Group.Maps.Derived

@[expose] public section

/-!
# The stable derived subgroup of a large maximal subgroup

Computing the derived series for the square of the faithful degree
many steps suffices. Every alternating group on at least five letters
contained in the maximal subgroup survives every step.
-/

namespace GI.Tables.Fixed.Recognition

open GI.Alternating GI.Service Subgroup

variable {G H X Y : Type} [Group G] [Group H] [Fintype X]
  [Fintype Y] [DecidableEq Y] {M : Subgroup G}

theorem coatom_map (e : G ≃* H) (hm : IsCoatom M) :
    IsCoatom (M.map e.toMonoidHom) := by
  let f := e.toMonoidHom
  have hi : Function.Injective f := e.injective
  have hs : Function.Surjective f := e.surjective
  constructor
  · intro h
    apply hm.1
    rw [← comap_map_eq_self_of_injective hi M,h,comap_top]
  intro K h
  have hle : M < K.comap f := by
    refine lt_of_le_not_ge ((map_le_iff_le_comap).mp h.le) ?_
    intro he
    exact h.not_ge (by
      calc
        K = (K.comap f).map f := (map_comap_eq_self_of_surjective hs _).symm
        _ ≤ M.map f := map_mono he)
  rw [← map_comap_eq_self_of_surjective hs K,hm.2 _ hle,map_top_of_surjective f hs]

theorem perfect_in_derived (u : G →* H) (P : Subgroup H)
    [Group.IsPerfect P] (hp : P ≤ u.range) (i : ℕ) :
    P ≤ (Subgroup.derivedSeries G i).map u := by
  induction i with
  | zero => rw [Subgroup.derivedSeries_zero,Subgroup.map_top]; exact hp
  | succ i ih =>
    rw [Subgroup.derivedSeries_succ,map_commutator]
    exact commutator_eq_self.ge.trans (commutator_mono ih ih)

def residual (M : Subgroup G) (n : ℕ) := Subgroup.derivedSeries M (n ^ 2)

theorem residual_perfect (D : Domain G X) (M : Subgroup G) :
    Group.IsPerfect (residual M (Fintype.card X)) := by
  have : Finite G := Finite.of_injective _ D.faithful
  have h := card_le_degree_pow _ (D.restrict M).faithful
  rw [Nat.card_eq_fintype_card (α := X),← sq] at h
  rw [isPerfect_iff,residual,← Subgroup.derivedSeries_succ,derivedSeries_stable h _ (Nat.le_succ _)]

def projection (M : Subgroup G) (n : ℕ) (e : G ≃* alternatingGroup Y) :
    residual M n →* alternatingGroup Y :=
  (e.toMonoidHom.comp M.subtype).comp (residual M n).subtype

theorem faithful (M : Subgroup G) (n : ℕ) (e : G ≃* alternatingGroup Y) :
    Function.Injective (projection M n e) :=
  (e.injective.comp M.subtype_injective).comp (residual M n).subtype_injective

theorem carries (M : Subgroup G) (n : ℕ) (e : G ≃* alternatingGroup Y)
    (s : Finset Y) (hs : 5 ≤ s.card) (hle : onLetters s ≤ M.map e.toMonoidHom) :
    onLetters s ≤ (projection M n e).range := by
  have ht : 5 ≤ Nat.card (Fin s.card) := by rw [Nat.card_fin]; exact hs
  have := GI.Alternating.perfect ht
  let j := onLettersEquiv s rfl
  have : Group.IsPerfect (onLetters s) :=
    Group.IsPerfect.ofSurjective (f := j.symm.toMonoidHom) j.symm.surjective
  rw [projection,MonoidHom.range_comp,Subgroup.subtype_range]
  apply perfect_in_derived
  rw [MonoidHom.range_comp,Subgroup.subtype_range]
  exact hle

theorem blocks (D : Domain G X) (hm : IsCoatom M) (e : G ≃* alternatingGroup Y)
    (hv : 5 ≤ Fintype.card Y) (hl : limit (Fintype.card Y) < Nat.card M) :
    Nontrivial (residual M (Fintype.card X)) ∧
      ∀ g ≠ 1, ∃ s, Block (projection M (Fintype.card X) e) g s := by
  have hu := Nat.card_congr (e.subgroupMap M).toEquiv
  obtain ⟨r,hr⟩ := Partition.large hv (coatom_map e hm) (hl.trans_eq hu)
  have := residual_perfect D M
  let f := projection M (Fintype.card X) e
  have := Group.IsPerfect.range f
  have hle : f.range ≤ M.map e.toMonoidHom := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val.val,g.val.property,rfl⟩
  refine ⟨?_,hr.block (faithful _ _ _) hle (carries _ _ _)⟩
  obtain ⟨x,hx⟩ := hr.large
  let s := Partition.cell r x
  have ht : 5 ≤ Nat.card (Fin s.card) := by rw [Nat.card_fin]; exact hx
  have := alternatingGroup.isSimpleGroup ht
  have : Nontrivial (onLetters s) := (onLettersEquiv s rfl).toEquiv.nontrivial
  have hm' : onLetters s ≤ M.map e.toMonoidHom := by
    rw [hr.equal]
    exact Partition.supported r x
  obtain ⟨a,ha,hne⟩ := (onLetters s).exists_ne_one_of_nontrivial
  obtain ⟨g,hg⟩ := carries M (Fintype.card X) e s hx hm' ha
  exact ⟨g,1,fun h => hne (hg.symm.trans (by rw [h,map_one]))⟩

end GI.Tables.Fixed.Recognition
