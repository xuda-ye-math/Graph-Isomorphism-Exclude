module

public import GITheory.Group.Affine.Summands.Chart
public import GIReduce.Table.Fixed.Represented.Enumeration

@[expose] public section

/-!
# Enumerating auxiliary representations of a primitive affine image

One candidate is produced for every nonzero translation. The group
estimate is used only for completeness. The program never inspects an
abelian factor order or searches over groups satisfying that estimate.
-/

namespace GI.Tables.Fixed.Represented.AffineScan

open GI.Linear
open scoped GI.Linear

variable {d k : ℕ} (x : ImageTask d k)

structure Results where
  data : List (Candidate x)
  length : data.length ≤ x.b
  complete : ∀ c, 14 + 3*c ≤ k + 4 → Simple.ComponentBound.{0} d (Scales.mk d).P c →
    abelianOrder x.P ≤ x.N^(k+4) ∨ ∃ y ∈ data, y.z.Bounded x.b d (max 2 c)

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [DecidableEq V]
    [Fintype V] {H : Subgroup (V ≃ₗ[K] V)} (A : Affine.Chart x.P H)
    (o : List V) (ho : ∀ v, v ∈ o) (hl : o.length ≤ x.b)
    (hb : Nat.card V = x.b) (hs : Function.Surjective A.linear)
    (hi : Irreducible H.subtype) (ha : abelianOrder x.P = x.b * abelianOrder H)

def colors (v : {v : V // v ≠ 0}) : Scan.Colors H v.val :=
  Scan.scan (x.gens.map A.linear) v.val o ho
    (by rw [listGroup_map,x.generated,Subgroup.map_top_of_surjective _ hs]) hi v.property

def candidate (v : {v : V // v ≠ 0}) : Candidate x := by
  let C := colors x A o ho hs hi v
  let E := C.explicit v.property o ho
  have ht : 1 ≤ C.L.n := Fin.pos (C.L.number v.val)
  exact ⟨A.representation E ht,(A.degree E ht).trans hb.le,
    ((C.blocks v.property).clusters.trans (by rw [hb]))⟩

def nonzero : List {v : V // v ≠ 0} :=
  (o.filter fun v => decide (v ≠ 0)).attachWith (· ≠ 0) (fun _ hv =>
    of_decide_eq_true (List.mem_filter.mp hv).2)

def listed : Results x where
  data := (nonzero o).map (candidate x A o ho hb hs hi)
  length := by
    rw [List.length_map,nonzero,List.length_attachWith]
    exact (List.length_filter_le _ _).trans hl
  complete := by
    intro c hk bound
    let C := colors x A o ho hs hi
    have hg := GammaHat.of_surjective A.linear hs x.classBound
    rcases OrbitBlocks.choice (fun v => (C v).system v.property) hi bound hg with hh | ⟨v,hv⟩
    · left
      rw [ha]
      have hm : abelianOrder H ≤ x.b^(13 + 3*c) := by
        rw [← hb]
        exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans hh
      refine (Nat.mul_le_mul_left _ hm).trans ?_
      rw [← pow_succ']
      exact (Nat.pow_le_pow_left x.rows _).trans
        (Nat.pow_le_pow_right (by have := x.min_size; omega) (by omega))
    right
    have hm : v ∈ nonzero o := (List.mem_attachWith _ _).mpr
      (List.mem_filter.mpr ⟨ho _,decide_eq_true v.property⟩)
    refine ⟨_,List.mem_map_of_mem hm,?_⟩
    have ht : 1 ≤ (C v).L.n := Fin.pos ((C v).L.number v.val)
    have he := A.bounded ((C v).explicit v.property o ho) (c := c) (d := d) ht hv
    rw [hb] at he
    exact he

end GI.Tables.Fixed.Represented.AffineScan
