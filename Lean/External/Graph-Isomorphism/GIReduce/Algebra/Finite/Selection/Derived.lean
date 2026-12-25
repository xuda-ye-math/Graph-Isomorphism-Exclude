module

public import GIReduce.Algebra.Finite.Selection.Image
public import GITheory.Group.Maps.Derived

@[expose] public section

/-!
# A nonzero centralizer layer over the scalar subgroup

Scan the derived series of the centralizer until its next term lies
inside the scalar subgroup. Adjoin the scalar subgroup to the previous
term. This produces a normal abelian section without computing a
composition series of the permutation cover.
-/

namespace GI.FiniteAlgebra.Dispatch.Frame

open Subgroup

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] [DecidableEq P]
    (N : Frame p P) (a c : List N.G)

def derived (k : ℕ) : List N.G :=
  let M := N.restrict c
  (NormalList.derived M.π M.points M.gens k).map (listGroup c).subtype

theorem derived_eq (k : ℕ) :
    listGroup (N.derived c k) = (Subgroup.derivedSeries (listGroup c) k).map (listGroup c).subtype := by
  let M := N.restrict c
  have he : listGroup (NormalList.derived M.π M.points M.gens k) = Subgroup.derivedSeries (listGroup c) k :=
    NormalList.derived_correct M.π M.points M.gens M.faithful M.full M.generated k
  let xs : List (listGroup c) := NormalList.derived M.π M.points M.gens k
  change listGroup (xs.map (listGroup c).subtype) = _
  rw [listGroup_map]
  exact congrArg (Subgroup.map (listGroup c).subtype) he

theorem derived_zero : listGroup (N.derived c 0) = listGroup c := by
  rw [N.derived_eq,Subgroup.derivedSeries_zero,Subgroup.map_top,subtype_range]

noncomputable abbrev residualGroup (N : Frame p P) :=
  Subgroup.derivedSeries N.G (Fintype.card P * Fintype.card P)

omit [DecidableEq P] in
theorem residual_killed : N.residualGroup ≤ N.imageMap.ker := by
  have : Finite N.action.left.range := Finite.of_surjective N.imageMap N.image_onto
  have hb : Nat.card N.action.left.range ≤ 2 ^ (Fintype.card P * Fintype.card P) := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_le_card_of_surjective _ N.image_onto).trans
      (card_le_degree_pow N.π N.faithful)
  rw [← Subgroup.map_eq_bot_iff,residualGroup,Subgroup.map_derivedSeries_eq N.image_onto]
  exact (isSolvable_iff_at_bound hb).mp N.solvable

def residualList :=
  NormalList.derived N.π N.points N.gens (Fintype.card P * Fintype.card P)

theorem residualList_correct : listGroup N.residualList = N.residualGroup :=
  NormalList.derived_correct N.π N.points N.gens N.faithful N.full N.generated _

theorem derived_limit_le :
    listGroup (N.derived c (Fintype.card P * Fintype.card P)) ≤ N.residualGroup := by
  rw [N.derived_eq]
  exact Subgroup.map_derivedSeries_le_derivedSeries _ _

theorem derived_limit [Group.IsSolvable N.G] :
    listGroup (N.derived c (Fintype.card P * Fintype.card P)) = ⊥ := by
  have hc : Nat.card (listGroup c) ≤ 2 ^ (Fintype.card P * Fintype.card P) := by
    rw [← Nat.card_eq_fintype_card]
    exact (listGroup c).card_le_card_group.trans (card_le_degree_pow N.π N.faithful)
  rw [N.derived_eq,(isSolvable_iff_at_bound hc).mp inferInstance,Subgroup.map_bot]

def last (m : ℕ) : ℕ :=
  ((List.range (m+1)).find? fun i => N.contains a (N.derived c i)).getD 0

theorem last_spec (h : ¬ listGroup c ≤ listGroup a)
    {m : ℕ} (hm : listGroup (N.derived c m) ≤ listGroup a) :
    let k := N.last a c m
    0 < k ∧ k ≤ m ∧ listGroup (N.derived c k) ≤ listGroup a ∧
    ¬ listGroup (N.derived c (k-1)) ≤ listGroup a := by
  let f := fun i => N.contains a (N.derived c i)
  cases e : (List.range (m+1)).find? f with
  | none =>
    exact False.elim (List.find?_eq_none.mp e m (List.mem_range.mpr (Nat.lt_succ_self _))
      ((N.contains_iff a _).mpr hm))
  | some k =>
    have hk : N.last a c m = k := by rw [last,e]; rfl
    obtain ⟨hf,i,hi,he,hmin⟩ := List.find?_eq_some_iff_getElem.mp e
    rw [List.getElem_range] at he
    subst i
    have hlt : k ≤ m := by rw [List.length_range] at hi; omega
    have hle := (N.contains_iff a _).mp hf
    have hp : 0 < k := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn,N.derived_zero] at hle
      exact h hle
    rw [hk]
    refine ⟨hp,hlt,hle,?_⟩
    have hn := hmin (k-1) (by omega)
    rw [List.getElem_range] at hn
    intro hl
    have hf' : f (k-1) = true := (N.contains_iff a _).mpr hl
    rw [hf'] at hn
    contradiction

def layerRows : List N.G :=
  let k := N.last a c (Fintype.card P * Fintype.card P)
  N.compact (a ++ N.derived c (k-1))

theorem layerRows_spec_of_le [(listGroup a).Normal] [(listGroup c).Normal]
    (h : listGroup a < listGroup c) (hr : N.residualGroup ≤ listGroup a) :
    let D := listGroup (N.layerRows a c)
    D.Normal ∧ listGroup a < D ∧ D ≤ listGroup c ∧ ⁅D,D⁆ ≤ listGroup a := by
  let k := N.last a c (Fintype.card P * Fintype.card P)
  obtain ⟨hp,_,hle,hn⟩ := N.last_spec a c h.not_ge ((N.derived_limit_le c).trans hr)
  let E := listGroup (N.derived c (k-1))
  have hnE : E.Normal := by
    rw [show E = listGroup (N.derived c (k-1)) from rfl,N.derived_eq]
    infer_instance
  have he : ⁅E,E⁆ ≤ listGroup a := by
    change listGroup (N.derived c k) ≤ _ at hle
    rw [show E = listGroup (N.derived c (k-1)) from rfl,N.derived_eq,← map_commutator,← Subgroup.derivedSeries_succ,
      Nat.sub_add_cancel (show 1 ≤ k from hp),← N.derived_eq]
    exact hle
  have hc : E ≤ listGroup c := by rw [show E = listGroup (N.derived c (k-1)) from rfl,N.derived_eq]; exact map_subtype_le _
  have hd : listGroup (N.layerRows a c) = listGroup a ⊔ E := by
    rw [layerRows,N.compact_eq,listGroup_append]
  rw [hd]
  refine ⟨inferInstance,lt_of_le_not_ge le_sup_left (fun hh => hn (le_sup_right.trans hh)),
    sup_le h.le hc,?_⟩
  rw [commutator_sup_left,commutator_sup_right _ _ E]
  exact sup_le (commutator_le_right _ _) (sup_le (commutator_le_left _ _) he)

theorem layerRows_spec [Group.IsSolvable N.G] [(listGroup a).Normal] [(listGroup c).Normal]
    (h : listGroup a < listGroup c) :
    let D := listGroup (N.layerRows a c)
    D.Normal ∧ listGroup a < D ∧ D ≤ listGroup c ∧ ⁅D,D⁆ ≤ listGroup a := by
  apply N.layerRows_spec_of_le a c h
  have hc := card_le_degree_pow N.π N.faithful
  rw [Nat.card_eq_fintype_card (α := P)] at hc
  rw [residualGroup,(isSolvable_iff_at_bound hc).mp inferInstance]
  exact bot_le

end GI.FiniteAlgebra.Dispatch.Frame
