module

public import GIReduce.Bound.Height.Local
public import GIReduce.Bound.Ordinary.Linear.Single

@[expose] public section

/-!
# A finite register of coordinate lifts

Retain one lift per kernel generator in each slot. Adjoining
the original denominator in the second projection makes the
paired graph exact. The register grows only polynomially in the
encoded internal request, including for noncompact inputs.
-/

namespace GI.Faithful.Ordinary.Frame

variable {d : ℕ} {j : Internal d} (F : Frame j)

open GI.Service

def registered (i : Fin F.m) :=
  F.roots.map fun k => (k,F.lift i k)

def pairs (i : Fin F.m) :=
  F.registered i ++ productGenerators [] F.rels

def lookup (i : Fin F.m) :=
  (F.pairs i).map MulEquiv.prodComm.toMonoidHom

theorem pairs_eq (i : Fin F.m) :
    listGroup (F.pairs i) = equalPairs (F.factor i) F.project := by
  rw [pairs,listGroup_append,listGroup_product,F.rels_eq,← F.ker_eq,
    show listGroup ([] : List F.kernel) = ⊥ by simp [listGroup]]
  apply equalPairs_generated _ _ _ _ bot_le
  · intro p hp
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hp
    exact (F.value i k).symm
  rw [registered,List.map_map]
  change listGroup (F.roots.map id) = ⊤
  rw [List.map_id,F.roots_generated]

theorem lookup_eq (i : Fin F.m) :
    listGroup (F.lookup i) = equalPairs F.project (F.factor i) := by
  rw [lookup,listGroup_map,F.pairs_eq]
  ext p
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ((mem_equalPairs _ _ r).mp hr).symm
  intro hp
  exact ⟨p.swap,((mem_equalPairs _ _ p).mp hp).symm,rfl⟩

theorem lookup_length (i : Fin F.m) :
    (F.lookup i).length = F.generators.length + j.cover.relations.length := by
  simp [lookup,pairs,registered,productGenerators,roots,rels,fullList,liftList_length]

theorem lookup_short (i : Fin F.m) : (F.lookup i).length ≤ j.measure^2 + j.measure := by
  rw [F.lookup_length]
  exact Nat.add_le_add F.short j.header.2.2

theorem entries_bound (s : Fin F.m → List (F.kernel × F.kernel))
    (hs : ∀ i, (s i).length ≤ j.measure^2 + j.measure) : ∑ i, (s i).length ≤ j.measure^4 := by
  have hm := j.min_measure
  have h : j.measure^2 + j.measure ≤ j.measure^3 := by
    have ht := Nat.le_self_pow (by decide : 2 ≠ 0) j.measure
    have he := Nat.mul_le_mul_left (j.measure^2) hm
    rw [pow_succ j.measure 2]
    omega
  have hc : F.m ≤ j.measure := F.count.trans j.header.1
  calc
    _ ≤ ∑ _i : Fin F.m, j.measure^3 := Finset.sum_le_sum (fun i _ => (hs i).trans h)
    _ = F.m * j.measure^3 := by simp
    _ ≤ _ := (Nat.mul_le_mul_right _ hc).trans_eq (pow_succ' j.measure 3).symm

end GI.Faithful.Ordinary.Frame
