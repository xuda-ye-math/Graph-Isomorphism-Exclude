module

public import GIE.Hypergraph.Edges
public import GIE.Backend.Identity

@[expose] public section

/-! # Two self-comparisons even on rejection -/

noncomputable section
namespace GIE.Hypergraph

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted GI.RAM.First.Quartic.Inflation
open GIE.Machine GI.FiniteAlgebra.Transport

structure Side where
  n : ℕ
  X : Edges n

abbrev Instance := Side × Side

abbrev equalOrder (q : Instance) := q.1.n = q.2.n

def parameter (q : Instance) := max 5 (max q.1.n q.2.n)

structure Same where
  n : ℕ
  X : Edges n
  Y : Edges n

def Same.sides (q : Same) : Instance := (⟨q.n,q.X⟩,⟨q.n,q.Y⟩)
def Same.diagonal (x : Side) : Same := ⟨x.n,x.X,x.X⟩

def equalPair (q : {q // equalOrder q}) : Same :=
  ⟨q.val.1.n,q.val.1.X,cast (congrArg Edges q.property.symm) q.val.2.X⟩

theorem sides_equalPair (q : {q // equalOrder q}) : (equalPair q).sides = q.val := by
  rcases q with ⟨⟨⟨r,X⟩,⟨s,Y⟩⟩,h⟩
  change r = s at h
  subst s
  rfl

variable (S : CoprimeSolver)

def Same.result (q : Same) : Option (GeneratorCoset (Perm (Fin q.n))) :=
  ((query q.X q.Y).solve S).answer

def Same.witness (q : Same) : Option (Fin q.n ≃ Fin q.n) :=
  (q.result S).map (fun z => z.rep⁻¹)

def group (x : Side) := Solvable.generators ((Same.diagonal x).result S)

theorem group_spec (x : Side) : Generates x.X (group S x) := by
  obtain ⟨l,h⟩ := ((query x.X x.X).solve S).stabilizer (self _)
  refine ⟨l,fun g => ?_⟩
  have p := (h (g⁻¹ : Perm (Fin x.n))).trans (spec x.X x.X _)
  rw [inv_inv] at p
  exact (Subgroup.inv_mem_iff (listGroup (group S x))).symm.trans p

theorem Same.witness_spec (q : Same) :
    (∀ f, q.witness S = some f → Isomorphism q.X q.Y f) ∧
    (q.witness S = none ↔ ¬∃ f, Isomorphism q.X q.Y f) := by
  obtain ⟨h,g⟩ := ((query q.X q.Y).solve S).witness
  constructor
  · intro f e
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp e
    exact (spec _ _ _).mp (h z hz)
  · rw [witness,Option.map_eq_none_iff,result]
    refine g.trans ?_
    apply not_congr
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨_,(spec q.X q.Y a).mp ha⟩
    · rintro ⟨a,ha⟩
      exact ⟨(a⁻¹ : Perm (Fin q.n)),(spec _ _ _).mpr (by simpa using ha)⟩

def witness (q : Instance) : Option (Fin q.1.n ≃ Fin q.2.n) :=
  if h : equalOrder q then
    cast (congrArg (fun s => Option (Fin q.1.n ≃ Fin s)) h) ((equalPair ⟨q,h⟩).witness S)
  else none

theorem same_witness (q : Same) : witness S q.sides = q.witness S := by
  unfold witness
  rw [dite_eq_left (show equalOrder q.sides from rfl)]
  rfl

def answer (q : Instance) : FullReply q.1.n q.2.n :=
  (witness S q,group S q.1,group S q.2)

theorem correct (q : Instance) : Correct q.1.X q.2.X (answer S q) := by
  refine ⟨?_,?_,group_spec S q.1,group_spec S q.2⟩
  · intro f e
    rcases q with ⟨⟨r,X⟩,⟨s,Y⟩⟩
    have h : r = s := order_eq f
    subst s
    change witness S (Same.sides ⟨r,X,Y⟩) = some f at e
    rw [same_witness] at e
    exact (Same.witness_spec S ⟨r,X,Y⟩).1 _ e
  · by_cases h : equalOrder q
    · have e := sides_equalPair ⟨q,h⟩
      change (equalPair ⟨q,h⟩).sides = q at e
      generalize equalPair ⟨q,h⟩ = z at e
      subst q
      exact (congrArg (· = none) (same_witness S z)).to_iff.trans (z.witness_spec S).2
    · exact iff_of_true (show witness S q = none from by rw [witness,dite_eq_right h])
        (fun ⟨f,_⟩ => h (order_eq f))

end GIE.Hypergraph
