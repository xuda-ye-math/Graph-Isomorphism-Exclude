module

public import GITheory.Abelian.Preliminary.Direct.Matching
public import GIReduce.Abelian.Preliminary.Direct.Script

@[expose] public section

/-!
# The direct script on an actual preliminary request

Correctness requires matching and residual answers on the actual
visited tests, and the equation answer only on an aligned paired
coset. The first and second images may use different permutation
charts. Equality of projection kernels suffices for both charts.
-/

namespace GI.Abelian.Preliminary

open GI.Faithful GI.FiniteAlgebra.Transport

variable {H P U W : Type} [Group H] [Group P] [Group U] [Group W]
    {G Q I : Type*} [Group G] [Group Q] {K : I → Type} [∀ i, Group (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)} {E : ∀ i, Subgroup (K i)}
    {q : H →* G} {f : H →* P} {g : H →* U} {z : H →* W}

theorem Presents.resolves [(product π e E).Normal]
    (hz : Presents q z (residualMap π e E)) : Resolves q z (product π e E) := by
  intro x y
  rw [hz x y,quotient_agree,residualMap,QuotientGroup.ker_mk']

namespace Direct.Script

variable [Finite I] [∀ i, Finite (K i)] [∀ i, (E i).Normal]
    [(product π e E).Normal] [(product π e (centers E)).Normal]
    (r : Request H) (d : Script (firstCopy r) r.second f g z)
    (m : Moves π e) (h : ∀ i, Heavy.Accept (E i))
    (uniform : ∀ i j, Nonempty (K i ≃* K j))
    (hr : r.Normalized q π e) (hf : Presents q f (joint π e E))
    (hg : Presents q g (residualMap π e E)) (hz : Presents q z (residualMap π e (centers E)))
    (hm : d.matched.solutions =
      f '' (q ⁻¹' (expansion π e (r.left.map q) E m h : Set G)))

include uniform hr hf hg hz hm

theorem calibrated : d.Calibrated := by
  rw [Calibrated,hm]
  exact stages π e (r.left.map q) E m h q f g z hf hg hz _ _
    (firstCopy_image r q) hr.covers uniform

theorem on_request (service : ∀ x : Stage H P U, x.Reply)
    (good : ∀ x ∈ d.dialogue.requests service,
      Stage.Good q (product π e (centers E)) x (service x)) :
    r.Good q (d.dialogue.run service) := by
  rw [Request.Good,d.correct service q _ hz.resolves
    (d.calibrated r m h uniform hr hf hg hz hm) good,firstCopy_image]
  rfl

end Direct.Script

end GI.Abelian.Preliminary
