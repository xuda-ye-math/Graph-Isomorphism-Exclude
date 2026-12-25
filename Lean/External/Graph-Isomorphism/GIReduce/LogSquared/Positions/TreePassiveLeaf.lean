module

public import GIReduce.LogSquared.Positions.TreePassiveSweep

@[expose] public section

/-!
# Enumerate the active image alone and present its kernel on passive points
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup Batch
variable {S I X Y : Type} [Group S] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {T : I → Type} [∀ i, Group (T i)]
    (A : Named S I) (ρ : RightAction S Y) (f : ∀ i, S →* T i)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

open GI.Service
variable [DecidableEq S] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (D : Service.Domain S X) (s : List S) (hs : listGroup s = ⊤)

open GI.LogSquared.Coordinates
variable [Fintype I] (h : Labels A ρ.toPerm f)
    (u : I → ℕ) (hu : ∀ i, Nat.card (T i) ≤ 2^u i)

abbrev terminalGroup := (MonoidHom.pi f).ker

def terminalDomain : Domain (terminalGroup f) Y where
  ρ := ρ.comap (terminalGroup f).subtype
  faithful := by
    intro x y he
    exact Subtype.ext (joint A ρ.toPerm f h x.val y.val
      (fun i => congrFun ((MonoidHom.mem_ker.mp x.property).trans
        (MonoidHom.mem_ker.mp y.property).symm) i) he)
  points := Finset.univ.toList
  covers := by simp
  nodup := Finset.nodup_toList _

def leafCap := 2^(∑ i, u i)

omit [DecidableEq S] [∀ i, DecidableEq (T i)] in
include hu in
theorem leaf_index : (terminalGroup f).index ≤ leafCap u := by
  rw [Subgroup.index_ker]
  refine (Subgroup.card_le_card_group _).trans ?_
  rw [Nat.card_pi,leafCap,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun i _ => hu i)

def terminalTest (g : S) := decide (MonoidHom.pi f g = 1)

omit [DecidableEq S] [∀ i, Fintype (T i)] in
theorem terminalTest_iff (g : S) : terminalTest f g ↔ g ∈ terminalGroup f :=
  decide_eq_true_iff

def leafTails := tails _ _ (terminalTest_iff f) s (leafCap u)
def leafGens := D.reduce (smallGenerators _ _ (terminalTest_iff f) s (leafCap u))

include hs hu in
theorem leaf_output :
    RightCosets.Output (terminalGroup f) (leafTails f s u) (leafGens f D s u) ∧
    (leafTails f s u).length ≤ leafCap u ∧ (leafGens f D s u).length ≤ Fintype.card X^2 := by
  let _ := Finite.of_injective _ D.faithful
  have hi := leaf_index f u hu
  have he := RightCosets.output _ _ (terminalTest_iff f) s _ hs hi
  exact ⟨⟨he.covers,he.distinct,by rw [leafGens,Domain.reduce_eq,he.generated]⟩,
    (RightCosets.count _ he.distinct he.covers).le.trans hi,D.reduce_bound _⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

