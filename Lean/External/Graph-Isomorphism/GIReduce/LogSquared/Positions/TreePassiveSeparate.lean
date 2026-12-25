module

public import GIReduce.LogSquared.Positions.TreePassiveBatches

@[expose] public section

/-!
# Separation of the entire common candidate without deleting passive coordinates
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup Batch
variable {S I Q : Type} [Group S] [Group Q] {T : I → Type} [∀ i, Group (T i)]
    (A : Named S I) (π : S →* Q) (f : ∀ i, S →* T i)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable [Fintype I] [DecidableEq I] {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (x y : V)
    (K : Finset I → Subgroup S) [∀ B, (K B).Normal]
    (E : ∀ B, R.Corrections ⊤ (R.orbitSpan (K B) x))
    (d : ∀ B, Step R (K B) x y) (w : I → ℕ) (M t : ℕ)

variable (c : GeneratorCoset S) (he : c.solutions = common A π f R x y K E d w M t)
variable (h : Labels A π f) (hc : ∀ B, R.Commutes (K B) (supported π f B))
    [∀ i, Finite (A.E i)] [Finite F] [Module.Finite F V] [Module.Finite F C]

include h hc he in
theorem separated [Finite S] (main : CFSG) :
    Separated R x c (A.onGroup (listGroup c.generators).subtype)
      (π.comp (listGroup c.generators).subtype).ker t := by
  intro Y hy hY g hg
  let L := listGroup c.generators
  have _ := hY.1
  have _ : Group.IsPerfect (Y.map L.subtype) := Group.IsPerfect.map _
  have hp : Y.map L.subtype ≤ π.ker := by
    rintro _ ⟨v,hv,rfl⟩
    exact hy hv
  have hm : A.movement (Y.map L.subtype) ≤ 4*t := (amount A L.subtype Y).le.trans hY.2
  obtain ⟨B,hb,hB⟩ := cover A π f h w M t hp hm
  have hs : Y.map L.subtype ≤ L := by
    rintro _ ⟨v,_,rfl⟩
    exact v.property
  exact locked A π f R x B (K B) (E B) t _ h (hc B) hB
    (fun u hu => difference A π f R x y K E d w M t c he B hb u (hs hu))
    main hm g.val (Subgroup.mem_map_of_mem _ hg)

end Passive

end Mixed
end GI.LogSquared.Positions
end

