module

public import GIReduce.Bound.LogSquared.Cyclic.Window
public import GIReduce.Bound.Height.Rows.Numbering

@[expose] public section

/-!
# Explicit numberings of the prime layers

Power the original cyclic generators, then enumerate only the image of
the resulting list. Equality is decided on the old permutation cover.
No generator of the full cyclic subgroup needs to be found.
-/

namespace GI.LogSquared.Cyclic
open GI.Faithful GI.Tables.Fixed

variable {d : ℕ} (J : TopBase d) (m p : ℕ)

def powers := ((J.cyclicLifts.map J.cover.project).map (fun x => x^m)).map
  (J.transition (m*p))

theorem span : listGroup (powers J m p) = layer J m p := by
  rw [powers,listGroup_map,Powers.generated J.subgroup m _ rfl]
  rfl

def generators := Service.fullList (layer J m p) (powers J m p) (span J m p)

theorem full : listGroup (generators J m p) = ⊤ := Service.fullList_eq _ _ _

theorem length : (generators J m p).length = J.cyclicLifts.length := by
  simp [generators,Service.fullList,Service.liftList,powers]

local instance : DecidableEq (layer J m p) :=
  letI : DecidableEq (J.powerCover (m*p)).denote := (J.level (m*p)).eqDenote
  inferInstance

/-- The enumeration limit must also be polynomial in the cover measure.
In particular, d can exceed that measure. -/
def entries := Numbering.elements (generators J m p) p

theorem complete (hp : p.Prime) (x : layer J m p) : x ∈ entries J m p :=
  CyclicGenerator.complete _ _ (full J m p) (Nat.le_of_dvd hp.pos (divides J m p)) x

variable (t : TopQuestion d)

theorem rounds_le {j N : ℕ} (hj : j < t.J.degree) (hN : t.measure ≤ N) :
    (j+2).minFac ≤ N := by
  have hs := t.degree_le.trans hN
  exact (Nat.le_of_dvd (by omega : 0 < j+2) (Nat.minFac_dvd _)).trans (by omega)

def count := t.q * (entries t.J m p).dedup.length

def numbering (hp : p.Prime) : Space t m p ≃ Fin (count m p t) :=
  ((Equiv.refl _).prodCongr (Rows.rank _ (complete t.J m p hp))).trans finProdFinEquiv

theorem count_le (hp : p.Prime) : count m p t ≤ d^2 := by
  have h := size t m p hp
  rwa [Nat.card_congr (numbering m p t hp),Nat.card_fin] at h

end GI.LogSquared.Cyclic
