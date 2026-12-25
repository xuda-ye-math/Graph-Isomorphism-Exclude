module

public import GIReduce.Bound.Solvable.Branch

@[expose] public section

/-!
# Bisection with an inherited agreement condition

Only the subset orbit on the current position set is generated.
The resulting cosets inherit agreement in the upper quotient. The
union of successful cosets is ternary-closed by the ordinary wreath
equalizer criterion.
-/

namespace GI.Faithful.Layer

open GI.Position GI.Position.Equalizer GI.FiniteAlgebra.Transport

variable {G H S : Type} [Group G] [Group H] [Group S] {q : ℕ}
    {w : S →* Wreath G (Fin q)} {f : G →* H} {rate : ℕ}
    {I J : Finset (Fin q)} {a : GeneratorCoset (S × S)}

theorem combine (hp : ready w I a) (hj : J ⊆ I) {n : ℕ}
    (R : ∀ b : {b // b ∈ boundedSpread w I J a}, Checked w rate n I b.val) :
    answers (collect ((boundedSpread w I J a).attach.map (fun b => (R b).data))).answer =
      constrained w I a := by
  apply collect_exact _ _ (closed w hp)
  intro x
  constructor
  · rintro ⟨r,hr,hx⟩
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hr
    rw [(R b).exact] at hx
    have h : b.val ∈ spread (Equalizer.positions w) J a := boundedSpread_eq w hp hj ▸ b.property
    exact ⟨spread_subset _ _ _ h hx.1,hx.2⟩
  · rintro ⟨hx,he⟩
    obtain ⟨b,hb,hx'⟩ := spread_covers (Equalizer.positions w) J a hx
    rw [← boundedSpread_eq w hp hj] at hb
    let z : {b // b ∈ boundedSpread w I J a} := ⟨b,hb⟩
    refine ⟨(R z).data,List.mem_map.mpr ⟨z,List.mem_attach _ z,rfl⟩,?_⟩
    rw [(R z).exact]
    exact ⟨hx',he⟩

theorem combine_bound (hp : ready w I a) (hj : J ⊆ I)
    (hn : 2 ≤ I.card) (hk : J.card = I.card/2)
    (R : ∀ b : {b // b ∈ boundedSpread w I J a},
      Checked w rate (2^(6*J.card)+2^(6*(I \ J).card)) I b.val) :
    (collect ((boundedSpread w I J a).attach.map (fun b => (R b).data))).visits ≤
      2^(6*I.card) := by
  have hb : (boundedSpread w I J a).length ≤ 2^I.card := by
    rw [boundedSpread_eq w hp hj]
    exact branch_count w I J a hp hj
  refine (collect_visits _ (k := 2^(6*J.card)+2^(6*(I \ J).card)) ?_).trans ?_
  · intro r hr
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hr
    exact (R b).bound
  · rw [List.length_map,List.length_attach]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _).trans
      (halves_time hn hk (Finset.card_sdiff_of_subset hj))

theorem combine_billed {n : ℕ}
    (R : ∀ b : {b // b ∈ boundedSpread w I J a}, Checked w rate n I b.val) :
    ((boundedSpread w I J a).attach.map fun b => (R b).audit ()).sum ≤
      (collect ((boundedSpread w I J a).attach.map (fun b => (R b).data))).visits * rate := by
  rw [collect]
  refine le_trans ?_ (Nat.mul_le_mul_right rate (Nat.le_add_left _ _))
  rw [List.map_map,← List.sum_map_mul_right]
  exact List.sum_le_sum fun b _ => (R b).billed

def bisect (hj : J ⊆ I) (hn : 2 ≤ I.card) (hk : J.card = I.card/2)
    (left : Solve w f rate J) (right : Solve w f rate (I \ J)) :
    Solve w f rate I :=
  fun a ha hp =>
    let R := fun b : {b // b ∈ boundedSpread w I J a} =>
      let hb : b.val ∈ spread (Equalizer.positions w) J a := boundedSpread_eq w hp hj ▸ b.property
      let h := halves_ready w I J a hp hb
      let he := (spread_subset _ _ _ hb).trans ha
      (left b.val he h.1).follow hj right he h.2
    ⟨collect ((boundedSpread w I J a).attach.map (fun b => (R b).data)),
      combine hp hj R,combine_bound hp hj hn hk R,
      fun u => ((boundedSpread w I J a).attach.map fun b => (R b).audit u).sum,
      combine_billed R⟩

end GI.Faithful.Layer
