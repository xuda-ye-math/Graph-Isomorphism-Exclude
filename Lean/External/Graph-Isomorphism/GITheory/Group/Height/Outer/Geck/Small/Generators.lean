module

public import GITheory.Group.Height.Outer.Geck.Bruhat.Basic
public import GITheory.Group.Height.Outer.Geck.Torus.Basic
public import GITheory.Group.Semisimple.Orders

@[expose] public section

/-!
# Short generators from the simple roots and their negatives

If each root subgroup has at most `2^k` elements, it needs at most
`k` generators. Concatenating one list for each sign of a simple root
then bounds the number of generators of the whole group.
-/

namespace GI.Geck.Bruhat

theorem RootWeights.card_root {G I : Type*} [Group G] {H : Subgroup G}
    {X : I → Subgroup G} {F : I → Type*} [∀ i, Field (F i)]
    (w : RootWeights H X F) (i : I) : Nat.card (X i) = Nat.card (F i) := by
  let f : F i → X i := fun a => ⟨w.x i a,w.x_mem i a⟩
  have hi : Function.Injective f := fun _ _ he =>
    w.inj i (congrArg (fun u : X i => u.val) he)
  have ho : Function.Surjective f := by
    intro u
    obtain ⟨a,ha⟩ := (w.mem i u.val).mp u.property
    exact ⟨a,Subtype.ext ha⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,ho⟩)).symm

namespace Datum

variable {G I : Type*} [Group G]

omit [Group G] in
private theorem length_concat {k : ℕ} (s : I → List G) (hs : ∀ i, (s i).length ≤ k)
    (l : List I) : (l.flatMap s).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (hs i)

variable [Finite G] [Finite I] (D : Datum G I)

theorem small_generators {k : ℕ} (gen : D.Generated)
    (hx : ∀ i, Nat.card (D.X i) ≤ 2^k) :
    ∃ xs : List G, listGroup xs = ⊤ ∧ xs.length ≤ Nat.card D.simple * (2*k) := by
  classical
  let _ := Fintype.ofFinite D.simple
  have bound (i : I) : ∃ s : List G, listGroup s = D.X i ∧ s.length ≤ k := by
    obtain ⟨s,hs,hl⟩ := Simple.log_generators (hx i)
    refine ⟨s.map (D.X i).subtype,?_,by simpa using hl⟩
    rw [listGroup_map,hs,Subgroup.map_top,Subgroup.subtype_range]
  choose s hs hl using bound
  let pair (i : D.simple) := s i ++ s (D.neg i)
  let labels := (Finset.univ : Finset D.simple).toList
  let xs := labels.flatMap pair
  refine ⟨xs,?_,?_⟩
  · have hle (i : D.simple) : D.X i ⊔ D.X (D.neg i) ≤ listGroup xs := by
      rw [← hs,← hs,← listGroup_append]
      apply Subgroup.closure_mono
      intro x hx
      exact List.mem_flatMap.mpr ⟨i,by simp [labels],hx⟩
    apply top_unique
    rw [← show Subgroup.closure {x : G | ∃ i : D.simple,
      x ∈ D.X i ∨ x ∈ D.X (D.neg i)} = ⊤ from gen]
    apply (Subgroup.closure_le _).mpr
    rintro x ⟨i,h|h⟩
    · exact hle i (Subgroup.mem_sup_left h)
    exact hle i (Subgroup.mem_sup_right h)
  have hpair (i : D.simple) : (pair i).length ≤ 2*k := by
    unfold pair
    rw [List.length_append,two_mul]
    exact Nat.add_le_add (hl i) (hl (D.neg i))
  have he : labels.length = Nat.card D.simple := by simp [labels,Nat.card_eq_fintype_card]
  rw [← he]
  exact length_concat pair hpair labels

theorem small_aut_power {k r : ℕ} (gen : D.Generated)
    (hx : ∀ i, Nat.card (D.X i) ≤ 2^k) (hr : Nat.card D.simple ≤ r) :
    Nat.card (MulAut G) ≤ Nat.card G ^ (r * (2*k)) := by
  obtain ⟨xs,hs,hl⟩ := D.small_generators gen hx
  exact Simple.aut_generators xs hs (hl.trans (Nat.mul_le_mul_right _ hr))

end Datum
end GI.Geck.Bruhat
