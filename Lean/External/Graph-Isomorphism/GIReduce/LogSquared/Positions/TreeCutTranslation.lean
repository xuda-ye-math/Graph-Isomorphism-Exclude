module

public import GIReduce.LogSquared.Positions.TreeCutDetect
public import GITheory.Group.Services.Search.Descend

@[expose] public section

/-!
# Normal subgroups either supply all translations or are silent
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.Service GI.Vector.Affine GI.Vector.Affine.Search
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (x : Job N)
    (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
    (A : Node N.G (Fintype.card P))

def dataOf : Equation (ZMod p) N.G N.V := ⟨N.action,x.f,x.cocycle,x.target⟩

include hs in
def translatedOrSilent (hk : Kills N.action A.group) :
    x.Reply ⊕ PLift (Silent N.action x.f A.group) := by
  cases e : x.visible A with
  | none => exact .inr ⟨hk,x.visible_none A e⟩
  | some g =>
    have t := x.visible_some A e
    exact .inl (x.byTranslations A.group A.gens A.generated hk hs t.1 t.2)

omit [DecidableEq P] in
include hn hs in
theorem visible_derived (hk : ¬ Kills N.action A.group) :
    ¬ Silent N.action x.f ⁅A.group,A.group⁆ := by
  intro h
  have hz := noFixed hs hk
  apply noncommuting x.cocycle hn hz (semisimple_normal hs A.group) hz
  apply h.commutes x.cocycle
  intro a ha b hb
  rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.commutator_mem_commutator ha hb)

def fromSolvable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) (k : ℕ) (A : Node N.G (Fintype.card P))
    (solvable : Group.IsSolvable A.group) (bound : Nat.card A.group ≤ 2^k)
    (active : ¬ Silent N.action x.f A.group) : x.Reply := by
  have hne : A.group ≠ ⊥ := fun h => active (h.symm ▸ silent_bot (dataOf x))
  cases k with
  | zero => exact False.elim ((A.group.one_lt_card_iff_ne_bot.mpr hne).not_ge bound)
  | succ k =>
    by_cases h : N.linearTest A.gens
    · have he := (N.linearTest_iff _).mp h
      rw [A.generated] at he
      cases translatedOrSilent x hs A he with
      | inl r => exact r
      | inr s => exact False.elim (active s.down)
    · have hk : ¬ Kills N.action A.group :=
        fun he => h ((N.linearTest_iff _).mpr (by rwa [A.generated]))
      let B := A.derived N.domain N.gens N.generated
      have hl : B.group < A.group := strict_derived A.group hne
      have hsol : Group.IsSolvable B.group :=
        Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hl.le)
      have hcard : Nat.card B.group ≤ 2^k := by
        have hle := (subgroup_doubles hl).trans bound
        rw [pow_succ] at hle
        omega
      exact fromSolvable hs hn k B hsol hcard (visible_derived x hs hn A hk)

end Cut

end Mixed
end GI.LogSquared.Positions
end

