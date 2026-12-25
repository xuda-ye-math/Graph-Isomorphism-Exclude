module

public import GITheory.LogSquared.Positions.SmallAxis

@[expose] public section

/-!
# Only large simple factors need the outer solvability condition
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

open Subgroup
open scoped GI.Linear
variable [Finite V] [IsSimpleGroup T] [Group.IsPerfect T] {p : J →* T}


omit [Finite V] [IsSimpleGroup T] [Group.IsPerfect T] in
theorem Sees.mono {m : ℕ} (h : Sees p m) (hn : m ≤ n) : Sees p n := by
  obtain ⟨l,hl,ht⟩ := h
  exact ⟨l,hl.trans hn,ht⟩

def LargeOuter (b : ℕ) : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S],
    b < Nat.card S → Group.IsSolvable (Simple.Outer S)

variable {b : ℕ} [Finite E]

theorem Critical.cutoff (c : Critical p) (hs : LargeOuter b)
    (hn : 14 ≤ n) (hb : 2*b ≤ n) : Sees p n := by
  by_contra hf
  have hr := c.radical (fun h => hf (h.mono hn))
  obtain ⟨q,hq,he,hk⟩ := c.quotient_map
  obtain ⟨M,hm,hsub,hmin⟩ := exists_minimalNormal q.ker hk
  have hna : ¬ IsMulCommutative M :=
    fun h => hmin.nontrivial (hr M hm inferInstance)
  obtain ⟨S,_,_,_,_,I,_,_,⟨e⟩⟩ := hmin.power hna
  rcases le_or_gt (Nat.card S) b with h|h
  · exact hf (c.small_axis e (by omega) (by omega))
  have := hs S h
  have hle : Subgroup.centralizer (M : Set (J ⧸ center J)) ≤ q.ker :=
    (c.centerless_socle M hna).le.trans bot_le
  have hi := Simple.index_kernel e q hq hsub hle
  apply hf
  apply Sees.mono _ hn
  apply c.axis_test e
  intro g hg
  rw [MonoidHom.mem_ker,← he]
  exact hi hg

theorem prime_cutoff (hs : LargeOuter b) (hn : 14 ≤ n) (hb : 2*b ≤ n) : PrimeTest n := by
  apply prime_of_critical _ (by omega)
  intro r _ T _ _ _ V _ _ _ L q hq
  exact hq.cutoff hs hn hb

end Test

theorem tuple_of_cutoff {E V : Type} [Field E] [Finite E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {b : ℕ} (hs : Test.LargeOuter b) :
    TupleTest (max 14 (2*b)) E V :=
  Test.tuple_of_prime (Test.prime_cutoff hs (le_max_left _ _) (le_max_right _ _)) (by omega)

end GI.LogSquared.Positions
end

