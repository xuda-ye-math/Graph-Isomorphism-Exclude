module

public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Recognition
public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Bounds
public import GIReduce.Bound.Ordinary.Elementary.Ledger

@[expose] public section

/-!
# Preparation and restoration ledger for one orbit equation

Count raw Schreier and factor lists, the fixed-space matrix, paired
exposure generators, and the letters and generator images of the
local permutation action. The paired kernel and the uncompressed
answer are charged on the original stabilizer cover. These are
structural charges, with arithmetic and sifting inside operations
accounted for separately.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport GI.Faithful GI.Tables

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

def orbitRawFee :=
  let i := w.orbitRep s O
  let l := w.points.filter (fun i => decide (w.orbitOf s i = O))
  ((Sift.stabilizerList (w.orbitLayer s).action O N.gens).length +
    (l.flatMap w.factorGens).length +
    (fixedTests N.action N.coords (w.orbitLiftGens s O) []).length * N.coords.gens.length) +
  (((w.exposedFactor i).pairs (w.lowList i)).length +
    w.orbitWidth s O * ((w.orbitGens s O).length + 1))

def orbitFee := w.recognitionFee (w.orbitRep s O) +
  (w.orbitRawFee s O + (w.orbitCover s O hs hn).liftFee (w.orbitWidth s O))

def orbitPower := max recognitionPower 27 + 1

variable {n a : ℕ} (h : Simple.ExceptionalOrder.{0} d a) (hz : N.Bounds n)

include hs hn hz in
theorem orbitRaw_bound (hm : w.orbitWidth s O ≤ n^6) : w.orbitRawFee s O ≤ n^26 := by
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have hp := Nat.pow_le_pow_left hz.degree 2
  rw [← pow_mul] at hp
  have hr : Fintype.card (w.Orbit s) ≤ n^6 := by
    change Fintype.card (Fin (w.orbitLayer s).count) ≤ _
    rw [Fintype.card_fin]
    exact (w.orbit_count s hs hn).trans hz.dimension
  have hs' := (Sift.stabilizerList_length (w.orbitLayer s).action O N.gens).trans
    (Size.mul hr (Size.mul (Size.one h₂) hz.gens))
  let l := w.points.filter (fun i => decide (w.orbitOf s i = O))
  have hl : l.length ≤ n^6 :=
    (List.length_filter_le _ _).trans ((w.row_bound hs hn).trans hz.dimension)
  have hf := (Query.flatMap_length_le l w.factorGens _ (fun i _ => w.factorGens_length i)).trans
    (Size.mul hl hp)
  have hw := (le_max_left _ _).trans hz.width
  have ht := (le_max_right _ _).trans hz.width
  have hrow := Size.mul (Size.mul ((w.orbitLiftGens_length s O).trans hp) ht) hw
  have he := (w.exposedPairs_bound (w.orbitRep s O)).trans (Size.mul (Size.one h₂) hp)
  have hg := Size.mul hm (Size.plus h₂ ((w.orbitGens_length s O).trans hp)
    (Size.one ((by decide : 1 ≤ 2).trans h₂)))
  rw [orbitRawFee]
  rw [fixedTests_length]
  exact Size.plus h₂ (Size.plus h₂ (Size.plus h₂ hs' hf) hrow) (Size.plus h₂ he hg)

include hz in
theorem orbitCover_bounds : (w.orbitCover s O hs hn).Bounds n := by
  have hp := Nat.pow_le_pow_left hz.degree 2
  rw [← pow_mul] at hp
  refine ⟨hz.large,hz.characteristic,hz.degree,?_,hz.points,(w.orbitGens_length s O).trans hp⟩
  change max (w.orbitCoords s O).gens.length (w.orbitCoords s O).tests.length ≤ _
  rw [(w.orbit_lengths s O).1,(w.orbit_lengths s O).2]
  exact hz.width

include h hz in
theorem orbitFee_bound :
    w.orbitFee s O hs hn ≤ projectedCap d (orbitScale d a * n) ^ orbitPower := by
  have hl := Nat.le_mul_of_pos_left n (orbitScale_pos d a)
  have hx : orbitScale d a * n ≤ projectedCap d (orbitScale d a * n) :=
    Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have hz' : N.Bounds (orbitScale d a * n) :=
    ⟨hz.large.trans hl,hz.characteristic,hz.degree.trans (Nat.pow_le_pow_left hl _),
      hz.width.trans (Nat.pow_le_pow_left hl _),hz.points.trans (Nat.pow_le_pow_left hl _),
      hz.gens.trans (Nat.pow_le_pow_left hl _)⟩
  have h₂ := (by decide : 2 ≤ 16).trans (hz'.large.trans hx)
  have hm := w.orbitDegree_size s O hs hn h hz
  rw [Fintype.card_fin] at hm
  have hr := (w.recognition_bound (w.orbitRep s O) hz').trans (Nat.pow_le_pow_left hx _)
  have hu := (w.orbitRaw_bound s O hs hn hz' hm).trans (Nat.pow_le_pow_left hx _)
  have hb := Frame.lift_fee (w.orbitCover_bounds s O hs hn hz') hm
  exact Size.plus h₂ hr (Size.plus h₂ hu hb)

end GI.Vector.Affine.Job.Seed
