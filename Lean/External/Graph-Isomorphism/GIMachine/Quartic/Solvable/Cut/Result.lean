module

public import GIMachine.Quartic.Solvable.Cut.Upper
public import GIMachine.Quartic.Solvable.Cut.Lower

@[expose] public section

/-!
# Preparing the residual job after a quotient success

The successful quotient reply supplies the restricted generators and
the representative for translating the target. The displacements of
these generators lie in the cut. They have the original coordinate
rows, and the same holds for the translated target.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula Image

namespace Job

variable (X : Job) (C : X.N.Cut) (b : GeneratorCoset X.N.G)
    (hb : b.solutions = (X.x.onQuotient C).solutions)

theorem residual_goal :
    (X.residual C b hb).row (X.residual C b hb).x.target =
      X.row (X.x.offset b.rep) :=
  congrArg Codec.nat.list.put
    (X.toFrame.lower_values C ⟨X.x.offset b.rep,X.x.offset_mem C b hb⟩)

theorem residual_offsets :
    (X.residual C b hb).rows ((X.residual C b hb).N.gens.map (X.residual C b hb).x.f) =
      X.rows (b.generators.map X.x.f) := by
  let y := X.residual C b hb
  let xs : List C.U := y.N.gens.map y.x.f
  have he : xs.map C.U.subtype = b.generators.map X.x.f := by
    unfold xs
    erw [List.map_map]
    exact X.toFrame.restrict_map b.generators X.x.f
  exact (X.toFrame.lower_rows C xs).trans (congrArg X.rows he)

end Job

variable {α : Type} {Γ : Context α} {X : α → Job}

theorem Input.residual (h : Input Γ X) (ev : Evaluates) (C : ∀ a, (X a).N.Cut)
    (hc : Word Γ (fun a => (X a).rows (C a).rows)) (b : ∀ a, GeneratorCoset (X a).N.G)
    (hb : ∀ a, (b a).solutions = ((X a).x.onQuotient (C a)).solutions)
    (hr : Word Γ (fun a => reply (X a).act (some (b a)))) :
    Input Γ (fun a => (X a).residual (C a) (b a) (hb a)) := by
  obtain ⟨hg,hw⟩ := parts (fun a => (X a).act) (fun a => some (b a)) h.toData.degree hr
  change PermList Γ (fun a => (b a).generators.map (X a).act) at hg
  change Scan.Table Γ (fun a => (X a).act (b a).rep) at hw
  refine ⟨(h.toData.lower ev C hc).restrict ev (fun a => (b a).generators) hg,?_,?_⟩
  · exact (h.displacements ev (fun a => (b a).generators) hg).congr
      fun a => ((X a).residual_offsets (C a) (b a) (hb a)).symm
  · exact (h.offset ev (fun a => (b a).rep) hw).congr
      fun a => ((X a).residual_goal (C a) (b a) (hb a)).symm

end GI.RAM.First.Quartic.Inflation.Solvable
