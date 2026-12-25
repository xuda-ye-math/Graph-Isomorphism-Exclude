module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Pencil.Back

@[expose] public section

/-!
# Semisimple small roots by moving operator comparisons
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Part

open Formula Double Double.Site.Prepared AnchorRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job


variable {c C : ℕ} (hc : 10*C+8017 ≤ c)

/-- Duplicate the centers by the derived subgroup, solve the resulting
moving pencil, then transport a successful relaxation back to one row
per center. A failed comparison instead issues the smaller jobs. -/
def pencils : Pencils c C := fun x => x.result hc

theorem pencils_renders : Pencils.Renders (pencils hc) := by
  intro α Γ w f r x h
  let _ : ∀ i, Finite (w i).x.K :=
    fun i => Finite.of_injective (x i).a.q.π (x i).a.q.inj
  let _ : ∀ i, Algebra (ZMod (w i).j.p) (x i).pencil.K := fun i => (x i).pencil.extension
  let _ : ∀ i, Algebra (ZMod (w i).j.p) (x i).pencil.C := fun i => (x i).pencil.primeAlg
  let _ : ∀ i, IsScalarTower (ZMod (w i).j.p) (x i).pencil.K (x i).pencil.C :=
    fun i => (x i).pencil.algTower
  have budget := h.input.frame.budget
  have v := Synchronization.Tree.derivedDeckDisplay h.demand budget
  have a := SemisimpleCase.situated x h.demand budget v
  have b := SemisimpleCase.observed x h.demand budget v h.input.masks
  refine Part.movingDelivered (fun i => (x i).a)
    (fun i => (x i).level.reach) (fun i => (x i).outcome) (fun i => (x i).retained)
    (fun i => (x i).pencil_width) (fun i => (x i).occurrences_bound)
    (fun i => (x i).hs) hc (fun i Q R e => (x i).finish Q R e)
    h.input a.routes b ?_
  intro β e Q R he native
  exact SemisimpleCase.delivered_finish (fun i => x (e i)) (h.demand.reindex e)
    (v.weaken (e := e) ⟨id,fun _ _ => rfl⟩) Q R he native

end GI.RAM.Auxiliary.SingleExponential.Components.Part
