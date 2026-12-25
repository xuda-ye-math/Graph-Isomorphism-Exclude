module

public import Isomorphism.LogSquared.LightRAM.RootData

@[expose] public section

/-! # Identify the native plan, its first frame and its exact output -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead
open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed
open GI.RAM.Quartic GI.FiniteAlgebra Module GI.Position.BudgetTest

namespace Root
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {t : α → ℕ} {x : ∀ i, Root (t i)} {aux : Solver}

section
variable {k m ℓ : ℕ} (r : Root k) (aux : Solver) (hl : 0 < ℓ) (eq : k = ℓ + height m)

abbrev job := launch r.N r.s r.hi r.hd r.hg r.hD r.hp r.ht r.limit r.e r.v
  (SpanField.extend r.e (aux r.p)) hl eq

abbrev selector (hm : r.N.degree ≤ m) : Source (r.job aux hl eq) :=
  launchSource r.N r.s r.hi r.hd r.hg r.hD r.hp r.ht r.limit r.e r.v
    (SpanField.extend r.e (aux r.p)) hl eq hm

theorem answer : (r.job aux hl eq).answer = r.output aux :=
  launch_answer r.N r.s r.hi r.hd r.hg r.hD r.hp r.ht r.limit r.e r.v
    (SpanField.extend r.e (aux r.p)) hl eq

theorem valid : Valid aux (r.job aux hl eq) := by
  subst k
  exact ⟨rfl,native_match r.N r.s r.hi r.hd r.hg r.hD r.hp r.ht r.limit,r.regular,r.faithful,r.ordered,
    r.N.b.equivFun.injective⟩

theorem size : (r.job aux hl eq).N.degree = (r.job aux hl eq).A.W.D :=
  (launch_size r.N r.s r.hi r.hd r.hg r.hD r.hp r.ht r.limit r.e r.v
    (SpanField.extend r.e (aux r.p)) hl eq).1

end

namespace Data
open GI.LogSquared.Wide.Wire.CoordinatePlay

variable (h : Data Γ x)
include h

theorem images : Word (Γ.bindFin fun i => (x i).N.n) (fun z =>
    (x z.1).row ((x z.1).N.b z.2)) := by
  let n := fun i => (x i).N.n
  have a := TowerReduction.axis (fun z : Σ i, Fin (n i) =>
    Pi.basisFun (x z.1).F (Fin (n z.1))) (h.field.liftFin n) (h.n.liftFin n)
    (fun z => z.2) (Num.finIndex Γ n)
  apply a.congr
  intro z
  apply congrArg (Elimination.row (x z.1).probes)
  ext j
  simp [Pi.basisFun_apply,Pi.single_apply,eq_comm]

end Data
end Root

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
