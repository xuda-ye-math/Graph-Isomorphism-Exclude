module

public import GIReduce.LogSquared.Positions.TreePassiveSeparate

@[expose] public section

/-!
# Reject empty intersections and make exactly one strict-gap call otherwise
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
variable [Fintype I] [DecidableEq I] {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (x y : V)
    (K : Finset I → Subgroup S) [∀ B, (K B).Normal]
    (E : ∀ B, R.Corrections ⊤ (R.orbitSpan (K B) x))
    (d : ∀ B, Step R (K B) x y) (w : I → ℕ) (M t : ℕ)

structure Task where
  c : GeneratorCoset S
  sub : Request (A.onGroup (listGroup c.generators).subtype)
    (ρ.comap (listGroup c.generators).subtype).toPerm.ker t

def reply (u : Task A ρ t) :=
  Answer _ _ _ (Chart.residualSet R x y u.c) u.sub

variable (h : Labels A ρ.toPerm f) (hc : ∀ B, R.Commutes (K B) (supported ρ.toPerm f B))
    [∀ i, Finite (A.E i)] [Finite F] [Module.Finite F V] [Module.Finite F C]
    {m : ℕ} (a : Basis (Fin m) F C) [DecidableEq S] (D : Service.Domain S X)
    (main : CFSG) [fv : ∀ i, Fintype (A.V i)] [dv : ∀ i, DecidableEq (A.V i)]
    [fc : ∀ i, Fintype (A.covectors i)] [dc : ∀ i, DecidableEq (A.covectors i)]
    [eq : ∀ c : GeneratorCoset S, DecidableEq (Subgroup (listGroup c.generators))]
    (pick : ∀ c : GeneratorCoset S, GI.Supplement.Chooser
      (join (A.onGroup (listGroup c.generators).subtype)
        (ρ.comap (listGroup c.generators).subtype).toPerm.ker t))

variable (z : Stack.Reply (common A ρ.toPerm f R x y K E d w M t))

include h hc a main in
def dispatch : Query (reply A ρ R x y t) (Stack.Reply (mixedSet R.action C x y)) := by
  have hn := common_necessary A ρ.toPerm f R x y K E d w M t
  have hw := z.sound
  cases hz : z.answer with
  | none =>
    rw [hz] at hw
    exact .done ⟨none,Set.eq_empty_of_forall_notMem (fun _ hg => by
      have q := hn hg
      rw [← hw] at q
      exact q) |>.symm,by simp [BudgetTest.Short]⟩
  | some c =>
    rw [hz] at hw
    let _ : Finite S := Finite.of_injective _ D.faithful
    have he := separated A ρ.toPerm f R x y K E d w M t c hw h hc main
    let L := listGroup c.generators
    refine Query.reindex (Reply := reply A ρ R x y t) (fun j => ⟨c,j⟩) ?_
    exact @residualPlan F V C S I _ _ _ _ _ _ _ _ R m a x y c (hn.trans hw.symm.subset) _
      (A.onGroup L.subtype) t _ X Y _ _ _ _ D (ρ.comap L.subtype)
      Finset.univ.toList (by simp) fv dv fc dc (eq c) (pick c) he

include h hc a main in
theorem dispatch_count (g : ∀ j, reply A ρ R x y t j) :
    ((dispatch A ρ f R x y K E d w M t h hc a D main pick z).requests g).length =
      if z.answer.isSome then 1 else 0 := by
  rcases z with ⟨_ | c,hw,hl⟩ <;> rfl

end Passive

end Mixed
end GI.LogSquared.Positions
end

