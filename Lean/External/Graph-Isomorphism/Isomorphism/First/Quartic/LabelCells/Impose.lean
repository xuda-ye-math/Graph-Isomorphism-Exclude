module

public import Isomorphism.First.Quartic.LabelCells.Prepare

@[expose] public section

/-!
# A uniform machine for a list of scoped constraints

The subgroup operand guarantees that every returned generator and
representative has a preimage in the scope. This gives literal equality
of output words in addition to equality of the represented sets.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.LabelCells

open GI.RAM GI.RAM.First.Labels GI.Tables
open GI.RAM.First.Listed.Merge (stream)

variable (D : Domain)

theorem send_read (a : Answer D.B.G)
    (ha : (GeneratorCoset.interpret a).solutions ⊆ Set.range D.S.embed) :
    D.S.send (D.S.read a) = a := by
  cases a with
  | none => rfl
  | some z =>
    have hr : ∀ y ∈ Set.range D.S.embed, D.S.embed (D.S.back y) = y := by
      rintro _ ⟨x,rfl⟩
      rw [D.S.inverse x]
    change z.solutions ⊆ Set.range D.S.embed at ha
    have hrep := hr z.rep (ha (mem_rightSet_self _ _))
    obtain ⟨_,_,hsub,_⟩ := lift_coset_inside_image D.S.embed (listGroup z.generators) z.rep ha
    have hmap : (z.generators.map D.S.back).map D.S.embed = z.generators := by
      rw [List.map_map]
      exact (List.map_congr_left (g := id) fun x hx =>
        hr x (hsub (Subgroup.subset_closure hx))).trans (List.map_id _)
    simp only [Fixed.Scope.send,Fixed.Scope.read,Option.map_some,GeneratorCoset.project,
      GeneratorCoset.lift,List.append_nil,hrep,hmap]

theorem impose_wire (l : List (Answer D.H)) :
    D.B.showAnswer ((fold D.B (D.S.operands l)).run D.B.f) =
      D.wire ((D.S.impose D.B.r D.B.t D.B.hd l).run D.B.f) := by
  have h := Tables.Listed.conjunction_exact D.B.R D.B.r D.B.t D.B.hd D.B.f
    (D.S.operands l) (fun q _ => D.B.valid q)
  rw [Exact,D.S.operands_exact] at h
  rw [fold,Fixed.Scope.impose,Query.run,Query.run_bind,Query.run,← D.wire_send,
    send_read D _ (h.le.trans (Set.image_subset_range _ _))]

theorem impose_log (l : List (Answer D.H)) :
    (fold D.B (D.S.operands l)).requests D.B.f =
      (D.S.impose D.B.r D.B.t D.B.hd l).requests D.B.f := by
  rw [fold,Fixed.Scope.impose,Query.requests,Query.requests_bind,Query.requests,List.append_nil]

universe u

theorem impose {ι : Type u} (D : ι → Domain) (l : ∀ i, List (Answer (D i).H))
    (hl : ∀ i, ∀ z ∈ l i, Compact (D i).B.p z) :
    Run (fun i => (D i).B)
      (fun i => pair (D i).header (stream (D i).S.base (l i)))
      (fun i => (D i).wire
        (((D i).S.impose (D i).B.r (D i).B.t (D i).B.hd (l i)).run (D i).B.f))
      (fun i => ((D i).S.impose (D i).B.r (D i).B.t (D i).B.hd (l i)).requests (D i).B.f) :=
  ((fold_run (fun i => (D i).B) (fun i => (D i).S.operands (l i))
    (fun i => (D i).S.operands_compact _ (hl i))).after (prepare D l)).congr
    (fun _ => rfl) (fun i => impose_wire (D i) (l i)) (fun i => impose_log (D i) (l i))

end GI.Graph.FirstPlans.Frame.Layers.Active.LabelCells
