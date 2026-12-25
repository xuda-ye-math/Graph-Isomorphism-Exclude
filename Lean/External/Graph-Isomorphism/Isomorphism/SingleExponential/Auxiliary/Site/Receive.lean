module

public import Isomorphism.SingleExponential.Auxiliary.Site.Send

@[expose] public section

/-!
# Restoring a projected restriction

Return to the old domain by a paired sift on the original generators.
Append all complementary masked generators and multiply the returned
representative by the old tail on the right. The final compression is
exactly the compression used by the next recursive frame.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open Adaptive TreeWire
open GI.Position.BudgetTest

namespace Question

section

variable {w : Site} (q : w.Question)

abbrev liftList (l : List (q.display.parts.block q.mask)) :=
  q.display.parts.lifted q.mask l

theorem project_list (l : List (q.display.parts.block q.mask)) :
    (q.liftList l).map w.j.u =
      l.map (extended q.display q.mask) ++
        (q.display.gens q.maskᶜ).map (extended q.display q.maskᶜ) := by
  unfold liftList Parts.lifted Parts.expand
  erw [List.map_map,List.map_append,List.map_map,List.map_map]
  rfl

def formed (r : q.job.q.Reply) : GeneratorCoset w.j.G :=
  ⟨q.liftList (Solvable.generators r.answer),
    (Solvable.representative r.answer).val.val * w.x.z⟩

theorem returned (r : q.job.q.Reply) :
    (if bit (r.answer = none) = 1 then Codec.nat.put 0 ++ [false]
     else Codec.nat.put 1 ++ Solvable.reply w.j.u
       (shorten w.j.read.D.test (some (q.formed r)))) = w.verdict (q.probe.convert r) := by
  rcases r with ⟨_|z,he,short⟩
  · rw [ite_eq_left (bit_true rfl)]
    rfl
  · rw [ite_eq_right (mt (bit_eq _).mp (Option.some_ne_none z))]
    rfl

end

namespace Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {q : ∀ i, (w i).Question} (h : Question.Visible Γ w q)
include h

theorem formed (r : ∀ i, (q i).job.q.Reply)
    (hr : Word Γ (fun i => Solvable.reply (q i).job.u (r i).answer)) :
    Word Γ (fun i => Solvable.reply (w i).j.u (some ((q i).formed (r i)))) := by
  let a := fun i => (r i).answer
  let f := fun i => extended (q i).display (q i).mask
  have c := h.input.recode h.chosen
  have w' : Word Γ (fun i => Solvable.reply (f i) (a i)) := c.reply a hr
  obtain ⟨l,z⟩ := Solvable.parts f a h.input.display.degree w'
  have s := h.input.extended h.rest
  have gens : PermList Γ (fun i => ((q i).formed (r i)).generators.map (w i).j.u) :=
    Word.congr (l.append s) (fun i => congrArg (Codec.permutation (w i).j.degree).list.put
      ((q i).project_list (Solvable.generators (a i))).symm)
  have rep : Scan.Table Γ (fun i => (w i).j.u ((q i).formed (r i)).rep) := by
    apply Word.congr (z.mul h.input.tail h.input.display.degree)
    intro i
    exact congrArg (Codec.permutation (w i).j.degree).put (map_mul (w i).j.u _ _).symm
  exact (Word.bit _ true).append (Word.append gens rep)

theorem receive (r : ∀ i, (q i).job.q.Reply)
    (hr : Word Γ (fun i => Solvable.reply (q i).job.u (r i).answer)) :
    Word Γ (fun i => (w i).verdict ((q i).probe.convert (r i))) := by
  have u := ScanRAM.shorten (fun i => (w i).j.u) (fun i => (w i).j.faithful)
    h.input.display.degree (fun i => (w i).j.read.D.test) (fun i => (w i).j.read.D.correct)
    (fun i => some ((q i).formed (r i))) (h.formed r hr)
  have t := Solvable.absent (fun i => (q i).job.u) (fun i => (r i).answer) hr
  exact (Word.iteEq t (Num.const _ 1) (Word.const _ (Codec.nat.put 0 ++ [false]))
    (Replay.tag 1 u)).congr fun i => (q i).returned (r i)

theorem ready : Probe.Ready Γ w (fun i => (q i).probe) :=
  ⟨h.read,h.degree,h.budget,fun e r hr => (h.reindex e).receive r hr⟩

end Visible
end Question

end GI.RAM.Auxiliary.SingleExponential.Double.Site
