module

public import GIReduce.Table.Fixed.Estimates.Radical.Oriented

@[expose] public section

/-!
# Combining corrections for all columns

On a given row, each column admits an inner correction by a row
stabilizer. Corrections from other columns lie in its centralizer
modulo the base. Their product therefore agrees with the marked
element on every column simultaneously.
-/

namespace GI.Tables.Fixed.Radical

open GI.Simple GI.ChiefStep GI.Tables.Label

variable {d k n a : ℕ} {x : ImageTask d k} {B : Node x}

theorem Column.swap {c e : Column B a} (h : c.upper.group ≤ e.center) :
    e.upper.group ≤ c.center :=
  Subgroup.map_le_iff_le_comap.mp (Subgroup.le_centralizer_iff.mp
    (Subgroup.map_le_iff_le_comap.mpr h))

namespace Combine

variable (hd : 5 ≤ d) (τ : RightAction x.P (Fin n)) (hb : B.group ≤ τ.toPerm.ker)
    (i : Fin n) (l : List (Column B a))

def marks (l : List (Column B a)) : Marking x.P :=
  l.foldr (fun c z => (c.correct τ hb i hd).toMarking.join z) (Marking.singleton x.P)

theorem positive : 1 ≤ (marks hd τ hb i l).active.card := by
  induction l with
  | nil => exact Marking.one_positive
  | cons c l ih =>
    rw [marks,List.foldr_cons,Marking.active_count]
    exact ih.trans (Nat.le_add_left _ _)

theorem stable : Preserves (marks hd τ hb i l).points (τ.stabilizer i)
    (marks hd τ hb i l).active := by
  induction l with
  | nil => exact Marking.one_stable _
  | cons c l ih => exact Marking.stable _ _ (c.correct τ hb i hd).stable ih

theorem mixed {u : ℕ} (hc : LocalCap d a u) (hu : 20 * (1 + Nat.clog 2 n) ≤ u) :
    (marks hd τ hb i l).Admissible d u := by
  induction l with
  | nil => exact Marking.one_admissible (by omega) (by omega)
  | cons c l ih => exact Marking.admissible ((c.correct τ hb i hd).valid u hc hu) ih

theorem correct (g : x.P) (hp : l.Pairwise (fun c e => c.upper.group ≤ e.center))
    (hg : g ∈ (marks hd τ hb i l).fixed) :
    ∃ w ∈ τ.stabilizer i, (∀ c ∈ l, w⁻¹ * g ∈ c.center) ∧
      ∀ c : Column B a, (∀ e ∈ l, e.upper.group ≤ c.center) → w ∈ c.center := by
  induction l with
  | nil =>
    exact ⟨1,(τ.stabilizer i).one_mem,by simp,fun c _ => c.center.one_mem⟩
  | cons c l ih =>
    have h := Marking.split (c.correct τ hb i hd).toMarking (marks hd τ hb i l) g hg
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hp
    obtain ⟨u,hu,hs,hc⟩ := (c.correct τ hb i hd).detect g h.1
    obtain ⟨v,hv,hl,hz⟩ := ih ht h.2
    refine ⟨u * v,(τ.stabilizer i).mul_mem hs hv,?_,?_⟩
    · rw [List.forall_mem_cons,mul_inv_rev,mul_assoc]
      refine ⟨c.center.mul_mem (c.center.inv_mem (hz c fun e he => Column.swap (hh e he))) hc,?_⟩
      intro e he
      have hm := hl e he
      have he' := hh e he hu
      rw [Column.center,← e.space.exact] at hm he' ⊢
      rw [MonoidHom.mem_ker] at hm he' ⊢
      rwa [map_mul,map_mul,map_inv _ u,he',inv_one,one_mul,← map_mul]
    intro e he
    rw [List.forall_mem_cons] at he
    exact e.center.mul_mem (he.1 hu) (hz e he.2)

end Combine

end GI.Tables.Fixed.Radical
