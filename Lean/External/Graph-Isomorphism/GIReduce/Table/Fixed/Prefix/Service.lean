module

public import GIReduce.Table.Fixed.Prefix.PrimitivePrice
public import GIReduce.Table.Fixed.Estimates.Radical.Joint
public import GIReduce.Table.Fixed.Estimates.Search.Price

@[expose] public section

/-!
# Completing the radical primitive service from automorphism orders

A fixed image exponent ten pays for the elementary radical bound.
The section search, preparation, alternating recognition, and both
merge modes are computed on the supplied generators. The structural
input is a single bound on automorphism group orders outside the
covered simple families.
-/

namespace GI.Tables.Fixed.Prefix

open GI.Tables.Fixed.Joint

variable {d a : ℕ} (r : Rates) (hd : 5 ≤ d) (aut : Simple.ExceptionalAut.{0} d a)

def jointRates (r : Rates) (a : ℕ) :=
  Large.rates (Builder.rates (OrderLocator.finalRates r a)) 10

def joint : Merge (jointRates r a) d :=
  ((OrderLocator.builder r hd aut 10).large (OrderLocator.finalRates r a) (by omega)).merge
    (by omega)

theorem joint_correct : (joint r hd aut).Correct :=
  Large.merge_correct _ _ (Builder.large_correct _ _ _)

theorem joint_priced : (joint r hd aut).Priced :=
  Large.merge_priced _ _ (Builder.large_priced _ _ _ (OrderLocator.ready r hd aut))

def splitRates (r : Rates) (a : ℕ) :=
  supplement (jointRates r a) (AtomSearch.extra (jointRates r a))

def find (r : Rates) (d a : ℕ) := AtomSearch.search (jointRates r a) d 10

def engine : Factory d 10 a where
  first := ((find r d a).splitter (splitRates r a)).finder
  build := prepare (find r d a) (splitRates r a) hd aut

def baseRates (r : Rates) (a : ℕ) := preparedRates (splitRates r a) 10 a

theorem engine_priced : (engine r hd aut).Priced (baseRates r a) where
  first := finder_priced _ _ (AtomSearch.priced _)
  build := fun y F h => prepare_priced _ _ hd aut y F h (AtomSearch.priced _) le_rfl

def merge : Merge (baseRates r a) d :=
  (Power.merge ((joint r hd aut).widen (AtomSearch.extra (jointRates r a))) 10).widen
    (Radical.Cost.total (splitRates r a) a)

theorem merge_correct : (merge r hd aut).Correct :=
  Merge.correct_widen _ _ (Power.merge_correct _
    (Merge.correct_widen _ _ (joint_correct r hd aut)))

theorem merge_priced : (merge r hd aut).Priced :=
  Merge.priced_widen _ _ (Power.merge_priced _ (Merge.priced_widen _ _ (joint_priced r hd aut)))

def finalRates (r : Rates) (a : ℕ) := resultRates (baseRates r a) a

def service : PrimitiveService (finalRates r a) d 10 :=
  (engine r hd aut).primitive hd aut (merge r hd aut)

theorem service_correct : (service r hd aut).Correct :=
  (engine r hd aut).primitive_correct hd aut _ (merge_correct r hd aut)

theorem service_priced : (service r hd aut).Priced :=
  (engine r hd aut).primitive_priced hd aut _ (engine_priced r hd aut) (merge_priced r hd aut)

end GI.Tables.Fixed.Prefix
