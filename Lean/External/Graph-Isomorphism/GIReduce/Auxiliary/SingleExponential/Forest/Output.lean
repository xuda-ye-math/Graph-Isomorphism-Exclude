module

public import GIReduce.Auxiliary.SingleExponential.Forest.Display

@[expose] public section

/-!
# The two decompositions of a normalized frame

Each decomposition retains the domains of the original action. Forgetting
these domains gives the factor data needed for the abstract recursion.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest

open Recursion

variable {q : Instance}

inductive Displayed (x : Frame history q) where
  | trivial (h : Subsingleton x.K)
  | product (positive : 0 < q.degree) (k : ℕ)
      (narrow : Display x (Fin k))
      (small : ∀ i, 12 * narrow.parts.n i ≤ q.degree)
      (three : Display x (Fin 3))
      (lower : ∀ i, q.degree ≤ 4 * three.parts.n i)
      (upper : ∀ i, 2 * three.parts.n i ≤ q.degree)

namespace Displayed

variable {x : Frame history q}

def normal : Displayed x → Normal x.K q.degree
  | .trivial h => .trivial h
  | .product hp k narrow hs three hl hu =>
    .product hp k narrow.parts hs three.parts hl hu

theorem subsingleton (h : group x = ⊥) : Subsingleton x.K := by
  have hn (g : x.K) : q.π g.val = 1 := Subgroup.mem_bot.mp
    (h ▸ (show q.π g.val ∈ group x from ⟨g.val,g.property,rfl⟩))
  exact ⟨fun a b => Subtype.ext (q.D.inj ((hn a).trans (hn b).symm))⟩

theorem exists_of_normalized {U : Tree q.X} (h : U.Normalized (group x)) :
    Nonempty (Displayed x) := by
  by_cases hn : group x = ⊥
  · exact ⟨.trivial (subsingleton hn)⟩
  obtain ⟨ha,hp,⟨P⟩⟩ := h.parts hn
  obtain ⟨k,D,hD⟩ := P.narrow
  have hq : 0 < q.degree := lt_of_lt_of_le (by decide : 0 < 12) hp
  obtain ⟨E,hE⟩ := P.three hq
  exact ⟨.product hq k ⟨D,ha⟩ hD ⟨E,ha⟩ (fun i => (hE i).1) (fun i => (hE i).2)⟩

end Displayed
end GI.Auxiliary.SingleExponential.Forest
