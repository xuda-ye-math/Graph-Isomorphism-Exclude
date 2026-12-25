module

public import GITheory.Bound.Enumeration.Scale
public import GIReduce.Abelian.Preliminary.Cover.Solve
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Product
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Ambient
public import GIReduce.Abelian.Preliminary.Quartic.Match.Visible.Slots
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Sizes

@[expose] public section

/-!
# A selected chart and its common action

All group and isomorphism fields are semantic indices. The physical
input remains the chart word and the shared work parameter. The
factorial bound on simple sections applies even when their ambient
groups have much larger orders.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

structure Layer where
  X : Query
  d : ℕ
  [dec : DecidableEq X.H]
  [index : Fintype X.I]
  nodup : X.C.rows.Nodup
  gen : listGroup X.B = ⊤
  G : Type
  [group : Group G]
  K : X.I → Type
  [groups : ∀ i, Group (K i)]
  [finite : ∀ i, Finite (K i)]
  q : X.H →* G
  π : G →* X.Q
  e : π.ker ≃* (∀ i, K i)
  valid : X.C.Valid q π e
  linked : X.L.Linked valid
  gamma : GammaHat d G
  onto : Function.Surjective π
  E : ∀ i, Subgroup (K i)
  [normal : ∀ i, (E i).Normal]
  accepted : ∀ i, GI.Abelian.Heavy.Accept (E i)
  T : Type
  [target : Group T]
  common : Match.Common π e T

attribute [instance] Layer.dec Layer.index Layer.group Layer.groups Layer.finite Layer.normal Layer.target

namespace Layer

variable (x : Layer)

abbrev board := x.valid.board x.accepted
abbrev size := Fintype.card x.X.I
abbrev width := x.valid.markWidth x.accepted
abbrev motion := x.valid.motion x.accepted x.common (x.valid.mark_le x.accepted)
  x.X.C.rowNumber x.onto
abbrev perm (g : x.X.H) := x.common.permutation (x.q g)
abbrev num := x.X.C.rowNumber

theorem count : x.X.C.rows.length = x.size :=
  (congrArg List.length (x.X.C.orderedRows_eq x.nodup)).symm.trans x.X.C.rowCount

theorem code (i : x.X.I) : x.X.code i = (x.num i).val + 1 := by
  rw [num,x.X.C.rowNumber_get x.nodup]
  rfl

theorem simple_embeds (i : x.X.I) (k : (x.board i).Index) :
    GI.EmbedsSym x.d ((x.board i).Atom k) := by
  let f := (Pi.evalMonoidHom x.K i).comp x.e.toMonoidHom
  have hf : Function.Surjective f := fun t => ⟨x.e.symm (Pi.mulSingle i t),by simp [f]⟩
  have hg := GammaHat.of_surjective f hf (x.gamma.subgroup x.π.ker)
  obtain ⟨hA,hW⟩ := x.valid.board_spec x.accepted i
  exact (x.board i).atom_embeds (x.valid.entry_onto i) hA hW hg k

theorem simple_bound (i : x.X.I) (k : (x.board i).Index) :
    Nat.card ((x.board i).Atom k) ≤ GI.Enumeration.workScale x.d :=
  (x.simple_embeds i k).card.trans (GI.Enumeration.factorial_le_work x.d)

theorem center (i : x.X.I) : x.X.C.computed.center i = (x.board i).inner := by
  have e := x.valid.prepare_eq x.accepted i
  unfold Cover.Chart.prepareRow at e
  unfold Cover.Chart.computed
  dsimp only [GI.Abelian.Heavy.Compute.centerList]
  rw [e]

theorem centralizer (i : x.X.I) :
    x.X.C.computed.centralizer i = (x.board i).ambient x.X.C.kernel := by
  have e := x.valid.prepare_eq x.accepted i
  unfold Cover.Chart.prepareRow at e
  unfold Cover.Chart.computed
  dsimp only [GI.Abelian.Heavy.Compute.centralizerList]
  rw [e]

end Layer
end GI.Quartic.Large.Linear.Jobs.ChartRAM

