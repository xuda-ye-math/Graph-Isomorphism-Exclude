module

public import GIReduce.Vector.SingleExponential.Anchors
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Node
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cut.Rows

@[expose] public section

/-!
# The test for the pure permutation subgroup

Use the inverse of the numbered permutation for both blocks. The first
block locates the new slot. Equality between its distinguished suffix
point and the moved old point detects the identity local map. The right
coset comparison is applied to the product with the second inverse.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image GI.Faithful
open First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Equalizer GI.Position.Batches GI.Position.Batches.Mixed
open EqualizerRAM First.Quartic.LabelScheme First.Affine.Chart

theorem regular (x : EvaluationRAM.Cell) : Anchored x.job.N.R.domain :=
  Anchored.regular x.Y x.D.positions x.D.localList x.D.complete x.D.full

namespace Purity

variable {α : Type} {Γ : Formula.Context α} {x : α → Prime.Job}
  (h : Exposed Γ (fun i => (x i).N.R) (fun i => (x i).B.v))
  (ha : ∀ i, Anchored (x i).N.R.domain)
  (g : ∀ i, (x i).N.A.ambient) (hg : Scan.Table Γ (fun i => (x i).amb (g i)))

include h hg in
theorem outer (j : ∀ i, Fin (x i).N.degree) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((Ordered.outer (x i).N.A.action (x i).d (g i))⁻¹ (j i)).val) := by
  let a := fun i => Fin.castAdd (x i).B.b (j i)
  apply ((hg.inv h.degree).apply (j := a) hj).congr
  intro i
  change ((cover (x i).d (x i).N.R.domain (x i).B.v (g i))⁻¹ (a i)).val = _
  unfold a
  rw [← map_inv,left,← map_inv]
  rfl

include h ha hg

theorem localMap (j : ∀ i, Fin (x i).N.degree) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => bit ((g i).val.base (Ordered.slot (x i).d (j i)) = 1)) := by
  let r := fun i => (Ordered.outer (x i).N.A.action (x i).d (g i))⁻¹ (j i)
  let a := fun i => mark (x i).d (x i).N.R.domain (x i).B.v (j i)
  let b := fun i => Fin.natAdd (x i).N.degree (a i)
  have w := read (fun i => (x i).d) (fun i => (x i).N.R.domain) (fun i => (x i).B.v)
    j hj h.marks
  have u := read (fun i => (x i).d) (fun i => (x i).N.R.domain) (fun i => (x i).B.v)
    r (outer h g hg j hj) h.marks
  apply (bit_eq_num ((hg.inv h.degree).apply (j := b) (h.count.add w)) (h.count.add u)).congr
  intro i
  let y := x i
  change bit (((cover y.d y.N.R.domain y.B.v (g i))⁻¹
      (Fin.natAdd y.N.degree (y.B.v (y.N.R.domain.anchor (Ordered.slot y.d (j i)))))).val =
    (Fin.natAdd y.N.degree (y.B.v (y.N.R.domain.anchor (Ordered.slot y.d (r i))))).val) = _
  rw [inverse,Fin.val_inj,(Fin.natAdd_injective _ _).eq_iff,y.B.v.injective.eq_iff]
  unfold r
  rw [Ordered.inverse_apply]
  exact congrArg bit (propext (ha i (g i) _))

theorem all : Num Γ (fun i => bit (∀ p, (g i).val.base p = 1)) := by
  let n := fun i => (x i).N.degree
  have test := localMap (x := fun z : Σ i, Fin (n i) => x z.1)
    (h.pull (Δ := Γ.bindFin n) Sigma.fst some (fun _ _ => rfl)) (fun z => ha z.1)
    (fun z => g z.1) (hg.liftFin n) Sigma.snd (Num.finIndex Γ n)
  apply (bit_forall (q := fun i j => (g i).val.base (Ordered.slot (x i).d j) = 1)
    h.count test).congr
  intro i
  refine congrArg bit (propext ⟨?_,fun f _ => f _⟩)
  intro f p
  obtain ⟨j,rfl⟩ := (Ordered.number (x i).d).symm.surjective p
  exact f j

end Purity

variable {α : Type} {Γ : Formula.Context α} {b : α → Cut.Batch}

theorem cosetMatches (h : Prime.Visible Γ (fun i => (b i).x))
    (ha : ∀ i, Anchored (b i).x.N.R.domain) :
    Seed.Matches Γ (fun i => cosets ((b i).x.N.A.pureSub (b i).I))
      (fun _ => QuotientGroup.mk 1) (fun i => (b i).f) := by
  intro β Δ e k he g z hg hz
  have v := h.pull e k he
  have hn := v.total
  let a := fun i => g i * (z i)⁻¹
  have t : Scan.Table Δ (fun i => (b (e i)).x.amb (a i).val) := by
    apply Word.congr (hg.mul (hz.inv hn) hn)
    intro i
    dsimp only [a]
    rw [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv]
    rfl
  apply (Purity.all v.exposed (fun i => ha (e i)) (fun i => (a i).val) t).congr
  intro i
  rw [cosets_iff]
  exact congrArg bit (propext ⟨fun h => ⟨(a i).property,h⟩,fun h => h.2⟩)

end GI.RAM.Auxiliary.SingleExponential.Mixed
