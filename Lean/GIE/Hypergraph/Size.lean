module

public import GIE.Hypergraph.Program
public import GITheory.Bound.Cost.Scale

@[expose] public section

/-! # Charging the two lists by vertex count and edge occurrences -/

noncomputable section
namespace GIE.Hypergraph

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted GI.RAM.First.Quartic.Inflation
open GIE.Machine GI.FiniteAlgebra.Transport

open GI.Tables GI.Tables.Label GI.LogSquared.Feedback

theorem roster_size {v : ℕ} (e : Finset (Fin v)) :
    (roster e).length ≤ v+1+v*(v+1) := by
  let l := ((order v).inside e).map Fin.val
  have hl : l.length ≤ v := by
    unfold l
    rw [List.length_map,Subset.Domain.inside_length]
    simpa using Finset.card_le_univ e
  change (Codec.nat.put l.length ++ l.flatMap Codec.nat.put).length ≤ _
  rw [List.length_append,Codec.nat_length]
  refine Nat.add_le_add (by omega) ((flatMap_length_le l Codec.nat.put ?_).trans
    (Nat.mul_le_mul_right (v+1) hl))
  intro j hj
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hj
  rw [Codec.nat_length]
  omega

def occurrences (q : Instance) := max q.1.X.length q.2.X.length

theorem size (x : Side) :
    x.word.length ≤ x.n+1+(x.X.length+1+x.X.length*(2*(x.n+1+x.n*(x.n+1))+1)) := by
  rw [Side.word,List.length_append,Codec.nat_length,records_length]
  refine Nat.add_le_add_left (Nat.add_le_add_left ?_ _) _
  let l := x.X.map fun e => 2*(roster e).length+1
  have p := l.sum_le_length_nsmul (2*(x.n+1+x.n*(x.n+1))+1) (by
    intro j hj
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hj
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (roster_size e)) _)
  simpa only [l,List.length_map,smul_eq_mul] using p

theorem side_paid {x : Instance → Side} (hv : ∀ q, (x q).n ≤ parameter q)
    (hm : ∀ q, (x q).X.length ≤ occurrences q) :
    Paid occurrences parameter (fun q => (x q).word.length) := by
  have v : Paid occurrences parameter (fun q => (x q).n) :=
    (Paid.scale _ _).mono fun q =>
      (hv q).trans ((Nat.le_add_right _ 2).trans (Scales.mk _).degree_le_P)
  have m : Paid occurrences parameter (fun q => (x q).X.length) :=
    (Paid.input _ _).mono hm
  have a := Paid.const occurrences parameter 1
  have s := (v.add a).add (v.mul (v.add a))
  exact ((v.add a).add ((m.add a).add
    (m.mul (((Paid.const _ _ 2).mul s).add a)))).mono (fun q => size (x q))

theorem paid : Paid occurrences parameter (fun q => (input q).length) := by
  have a := side_paid (x := Prod.fst)
    (fun _ => (le_max_left ..).trans (le_max_right ..)) (fun _ => le_max_left ..)
  have b := side_paid (x := Prod.snd)
    (fun _ => (le_max_right ..).trans (le_max_right ..)) (fun _ => le_max_right ..)
  exact ((((Paid.const _ _ 2).mul a).add (.const _ _ 1)).add b).mono fun q =>
    (pair_length q.1.word q.2.word).le

end GIE.Hypergraph
