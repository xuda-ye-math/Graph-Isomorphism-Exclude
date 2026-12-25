module

public import GITheory.LogSquared.Positions.MoveGap

@[expose] public section

/-!
# Testing the movement gap on sections of the target
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Named
open Movement
variable {G H I J Q : Type} [Group G] [Group H] [Group Q] (A : Named G I)

def onGroup (u : H →* G) : Named H I where
  E := A.E
  V := A.V
  action i := pull (A.action i) u

variable [Fintype I] {q : G →* Q} {k : ℕ}

theorem gap_onGroup (h : A.Gap q k) (u : H →* G) {S : Type} [Group S]
    (p : H →* S) (he : (q.comp u).ker ≤ p.ker) : (A.onGroup u).Gap p k := by
  intro B hB hb
  have hn : ¬ B.map u ≤ q.ker := fun hl => hb fun x hx => he (hl (mem_map_of_mem u hx))
  have hw := h _ (Group.IsPerfect.map u) hn
  simp only [movement,along] at hw
  exact hw

variable [Fintype J] [∀ i, Finite (A.E i)] [Finite G] {T : J → Type}
    [∀ j, Group (T j)] [∀ j, Finite (T j)] [∀ j, IsSimpleGroup (T j)]
    [∀ j, Group.IsPerfect (T j)]

theorem gap_subproduct (main : CFSG) (hq : Surjective q) (h : A.Gap q k)
    (v : (∀ j, T j) →* Q) (hv : Injective v) :
    k * Fintype.card J ≤ countRate * A.linearCost ∧
    k * (∑ j, Nat.clog 2 (Nat.card (T j))) ≤ orderRate * A.squareCost := by
  obtain ⟨D⟩ := RadicalFree.exists_lift q hq v hv
  have he : (q.comp D.L.subtype).ker ≤ D.proj.ker := by
    intro x hx
    exact MonoidHom.mem_ker.mpr (hv ((D.agrees x).symm.trans
      ((MonoidHom.mem_ker.mp hx).trans (map_one v).symm)))
  have := A.gap_onGroup h D.L.subtype D.proj he
  let _ : ∀ i, Finite ((A.onGroup D.L.subtype).E i) := fun i => inferInstanceAs (Finite (A.E i))
  exact (A.onGroup D.L.subtype).gap_price D.proj main D.onto this

end Named

end GI.LogSquared.Positions
end

