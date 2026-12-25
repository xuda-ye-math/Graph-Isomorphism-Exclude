module

public import GIReduce.LogSquared.Positions.TreeCutEncode
public import GIReduce.LogSquared.Positions.TreeRanks

@[expose] public section

/-!
# Test the two extreme ranks and unequal dimensions before issuing any stack request
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
open scoped GI.LogSquared.Positions.Mixed.Stack
variable {F K L : Type} [Field F] [Group K] [Group L] {f : K →* L}
variable {G P V : Type} [Group G] [AddCommGroup V] [Module F V]
    [Fintype P] [DecidableEq P] [DecidableEq K]
    (D : Domain K P) (j : G →* K) (hj : Function.Injective j) (s : Passive.Seeds G)
    (U : Blocks.Sections.Cover F F G V) {n r : ℕ} (b : Basis (Fin n) F V)
variable (hs : ∀ g ∈ (f.comp j).ker, ∃ c : Fˣ, ∀ x, U.act g x = (c : F) • x)
    {X Y : Submodule F V} {Q : Type} {R : Q → Type} {fee : Q → ℕ}
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (send : ∀ q : Packet F f, Plan R fee (hit q) (packetSize q p))

def allLabels : Stack.Reply (Set.univ : Set G) := by
  refine ⟨some ⟨s.entries,1⟩,?_,?_⟩
  · change RightSet (listGroup s.entries) 1 = Set.univ
    rw [s.top]
    exact Set.eq_univ_of_forall (fun _ => Subgroup.mem_top _)
  · intro c h
    cases h
    exact s.short

def sendBases (bx : IndexedBasis F X) (byy : IndexedBasis F Y) :
    Plan R fee (labels U X Y) (charge (finrank (ZMod p) F) X) := by
  obtain ⟨r,a⟩ := bx
  obtain ⟨m,c⟩ := byy
  by_cases he : r = m
  · subst m
    by_cases ht : r = 0 ∨ r = n
    · have hu : labels U X Y = Set.univ :=
        (Stack.label_set a (projective U) c).symm.trans
          (Stack.extreme b (projective U) _ _ (Stack.frame_injective a) (Stack.frame_injective c) ht)
      rw [hu]
      exact ⟨.done (allLabels s),fun _ => Nat.zero_le _⟩
    have hr : 0 < r := Nat.pos_of_ne_zero (fun h => ht (.inl h))
    exact widen (finish (send (encode D j hj s U b hs a c hr))
      (decode D j hj s U b hs a c hr)) (encode_price D j hj s U b hs a c hr p).le
  · exact ⟨.done ⟨none,(Stack.different a (projective U) c he).symm,
      fun _ h => by contradiction⟩,fun _ => Nat.zero_le _⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

