module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.SplitRule
public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# Posting the intersection and the translated quotient

Only a nonempty lower reply gives rise to an upper call. The upper
command consists of the stored header followed by a newly computed
packet, using the actual stabilizer and representative.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Split

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Derivation Formula Image GI.FiniteAlgebra.Transport
open GI.FiniteAlgebra.Dispatch (Result)
open GI.RAM.Quartic.Aligned.Common
open Solvable.Control (runs_of_range leave)

variable {α : Type} {Γ : Formula.Context α}

theorem read_divide (q : α → Intersection)
    (h : Word Γ (fun i => (q i).input)) :
    Word Γ (fun i => (q i).header) ∧ Num Γ (fun i => (q i).j) ∧
      Input Γ (fun i => (q i).X) ∧ Word Γ (fun i => (q i).X.rows (q i).C.rows) := by
  unfold Intersection.input divide at h
  obtain ⟨header,h⟩ := Fields.split h
  obtain ⟨j,h⟩ := Labels.readNat h
  obtain ⟨packet,rows⟩ := Fields.split h
  exact ⟨header,j,Input.read packet,rows⟩

theorem continue_word (q : α → Intersection)
    (h : Word Γ (fun i => (q i).input))
    (hr : Word Γ (fun i => reply (q i).X.act (q i).u)) :
    Word Γ (fun i => next (q i).X (q i).C (q i).header (q i).u) := by
  have test := absent (fun i => (q i).X.act) (fun i => (q i).u) hr
  refine cases_word test ?_ ?_
  · apply (Word.const _ (done [false])).congr
    intro i
    rw [show (q i.val).u = none from i.property]
    rfl
  · let e := @Subtype.val α (fun i => (q i).u ≠ none)
    let t := q ∘ e
    choose b he using fun i : {i // (q i).u ≠ none} =>
      Option.ne_none_iff_exists'.mp i.property
    obtain ⟨head,_,k,hc⟩ := read_divide t (h.reindex e)
    have hz : Word (Γ.reindex e) (fun i => reply (t i).X.act (some (b i))) :=
      (hr.reindex e).congr
        (fun i => congrArg (reply (t i).X.act) (he i))
    obtain ⟨hs,hw⟩ := parts (fun i => (t i).X.act) (fun i => some (b i)) k.degree hz
    have u := k.second (fun i => (t i).C) hc b hs hw
    have store := (Fields.frame_word k.packet).append ((Fields.frame_word hc).append hw)
    apply ((Num.const _ 6).put.append ((Fields.frame_word (head.append u.packet)).append store)).congr
    intro i
    rw [he i]
    rfl

theorem runsDivide : Runs acceptDivide := by
  refine runs_of_range Intersection.rule ?_ ?_
  · intro α Γ q h
    obtain ⟨_,j,k,hc⟩ := read_divide q h
    exact (Word.bit Γ true).append (j.put.append (k.lower (fun i => (q i).C) hc).packet)
  · intro α Γ q l he h z
    have hl : l = fun i => (q i).link := funext (fun i => (Option.some.inj (he i)).symm)
    subst l
    exact continue_word q h z

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Split
