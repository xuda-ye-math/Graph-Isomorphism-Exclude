module

public import Isomorphism.Protocol
public import GIModel.Lengths

@[expose] public section

/-!
# Characterizing the required witness

Two positive answers differ by an automorphism of the target. Thus
an implementation can choose any successful root and component matching.
-/

namespace GI.Graph

open SimpleGraph

variable {n d : ℕ} {G H : SimpleGraph (Fin n)}
  {a b : Option (Equiv.Perm (Fin n))} {out : Bits}

theorem witnessCode.of_correct (ha : Correct G H a) (hb : Correct G H b) :
    witnessCode G H a ((Codec.answer n).put b) := by
  cases a with
  | none =>
    cases b with
    | none => exact witnessCode.literal _ _ _
    | some τ => exact False.elim (ha ⟨isoOfCorrect hb⟩)
  | some σ =>
    cases b with
    | none => exact False.elim (hb ⟨isoOfCorrect ha⟩)
    | some τ =>
      let h := (isoOfCorrect ha).symm.trans (isoOfCorrect hb)
      have e : ((SimpleGraph.Iso.refl : G ≃g G).toEquiv.trans σ).trans h.toEquiv = τ := by
        apply Equiv.ext
        intro i
        change τ (σ.symm (σ i)) = τ i
        rw [Equiv.symm_apply_apply]
      exact ⟨.refl, h, by rw [Option.map_some, e]⟩

theorem witnessCode.iff_correct (ha : Correct G H a) :
    witnessCode G H a out ↔ ∃ b, Correct G H b ∧ out = (Codec.answer n).put b := by
  constructor
  · exact fun h => h.exact ha
  · rintro ⟨_, hb, rfl⟩
    exact .of_correct ha hb

theorem witnessCode.length (h : witnessCode G H a out) :
    out.length ≤ (n+1)^2 + 1 := by
  obtain ⟨_, _, rfl⟩ := h
  exact output_length_le _

theorem compare_witness (f : StringSolver (max 5 d))
    (hG : DegreeBound G d) (hH : DegreeBound H d) (hb : Correct G H b) :
    witnessCode G H (compareGraphs f G H hG hH) ((Codec.answer n).put b) :=
  .of_correct (flags_of_string f G H hG hH) hb

end GI.Graph
