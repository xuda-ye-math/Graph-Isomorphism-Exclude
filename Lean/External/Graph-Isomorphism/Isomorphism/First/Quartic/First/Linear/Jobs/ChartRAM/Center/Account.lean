module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Center.Job

@[expose] public section

/-!
# Reusing the center edge at the mixed callback

The edge bound is independent of the input pair. In particular it
also applies when the membership test replaces an invalid table by
the identity.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Abelian.Preliminary.Centers

namespace Twin

variable (t : Twin)

variable (hd : 5 ≤ t.x.d) (hm : t.x.L.Masked) (p : t.Pair)

theorem full : True → True → listGroup t.N ≤ listGroup (t.test p).right.generators :=
  fun _ _ => Centers.diagonal_le t.x.q t.Z t.x.C t.W t.hw t.x.B p t.x.cut.denominator
    t.x.gen t.x.C.residual

theorem account {w k : ℕ} (hw : t.x.L.Bounded w t.x.s)
    (models : GI.CFSG.Factors) {v : t.x.I → ℕ}
    (adm : ∀ i, Admissible (t.x.K i) (v i)) :
    let F := (t.job hd hm p).F
    F.taskMass ≤ GI.CFSG.Scale.ledger * total v ∧ Mixed.Edge t.x.d (Mixed.factor t.x.d k)
      (state t.x.K v t.x.Q w t.x.n t.x.s) (Mixed.ordinary F) := by
  let _ : ∀ i, (t.E i).Normal := t.normal
  let _ : (product t.x.π t.x.e (Direct.centers t.E)).Normal := t.centers_normal
  have he : listGroup t.N =
      (product (Centers.top t.x.π t.Z) (decomposition t.x.π t.x.e t.E)
        (rowDiag t.E)).comap (Paired.denote t.x.q t.Z) := by
    rw [product_eq_diag]
    exact Paired.relations_comap t.x.q t.Z t.x.C t.W t.hw _ t.x.C.residual
      t.x.cut.denominator t.hN
  have width := Paired.width t.x.q t.Z t.x.C t.W t.hw t.x.L t.x.geometry.action t.ht hw
  exact Centers.account t.E t.cut he t.B t.gen t.gamma (t.test p) t.L t.geometry
    t.accepted models adm (Paired.growth t.x.K t.cut t.B t.gen t.gamma (t.test p)
      t.L t.geometry width) (A := Mixed.factor t.x.d k)

end Twin
end GI.Quartic.Large.Linear.Jobs.ChartRAM
