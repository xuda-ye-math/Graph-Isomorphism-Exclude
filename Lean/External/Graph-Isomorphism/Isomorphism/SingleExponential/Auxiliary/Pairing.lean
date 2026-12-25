module

public import Isomorphism.SingleExponential.Auxiliary.Packet
public import Isomorphism.SingleExponential.Subset.Triple

@[expose] public section

/-!
# The ordered product inside its parent action

The batch and complement are supported on disjoint positions. Their
product acts faithfully on the original numbered domain. The same
domain is used for the pair intersections and for final recovery.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed Prime Cut
open GI.Position.Equalizer EqualizerRAM GI.RAM.ShortRead Coupling

namespace Pairing

variable (b : Cut.Batch)

abbrev T := b.x.N.A.retainedGroup b.x.N.η b.roll b.i
abbrev G := b.eligible × T b
abbrev ψ := b.x.N.A.projection b.x.N.η b.roll b.i
abbrev proj := b.K.subtype.comp (ψ b)
abbrev v := b.x.actualParent b.i
abbrev joined : G b →* b.x.N.A.ambient :=
  Coupling.product b.eligible.subtype (proj b)
    (fun g k => b.x.N.A.batch_commute b.I ⟨g.val,g.property.1⟩ k.val)

theorem injective : Function.Injective (joined b) := by
  intro a d he
  have h := b.x.N.A.unique b.I (v := a.2.val) (u := d.2.val)
    (m := ⟨a.1.val,a.1.property.1⟩) (n := ⟨d.1.val,d.1.property.1⟩) he
  have ha := congrArg Subtype.val h.2
  exact Prod.ext (Subtype.ext ha) (Subtype.ext h.1)

abbrev u : G b →* GI.Faithful.Perm b.x.a.width := b.x.amb.comp (joined b)

theorem faithful : Function.Injective (u b) :=
  (ambient_faithful b.x.N.R b.x.B.v).comp (injective b)

theorem left (g : b.eligible) : u b (g,1) = b.perm g :=
  congrArg b.x.amb (one_mul _)

theorem right (g : T b) : u b (1,g) = v b g :=
  congrArg b.x.amb (mul_one _)

theorem table (g : b.eligible) (z : T b) : u b (g,z) = v b z * b.perm g :=
  map_mul b.x.amb _ _

abbrev domain := b.x.N.R.domain.restrict (joined b) (injective b)

def solve (q : Pair (G b)) : q.Reply :=
  let := b.x.N.A.ambientEq
  Equalizer.solve (domain b) b.x.N.R.positionsDomain q
    (b.x.N.A.ambient.subtype_injective.comp (injective b))

theorem wiring : cover b.x.d (domain b) b.x.B.v = u b :=
  cover_restrict b.x.d b.x.N.R.domain b.x.B.v (joined b) (injective b)

abbrev ρ := BudgetTest.movePoints (T := T b) b.testMap

end Pairing

variable {α : Type} {Γ : Formula.Context α} {b : α → Cut.Batch} {w : α → Win}

namespace View

variable (h : View Γ b)
include h

set_option maxHeartbeats 600000 in
theorem intersection (q : ∀ i, Pair (Pairing.G (b i)))
    (hl : Word Γ (fun i => Pullback.coset (Pairing.u (b i)) (q i).left))
    (hr : Word Γ (fun i => Pullback.coset (Pairing.u (b i)) (q i).right)) :
    Word Γ (fun i => Pullback.reply (Pairing.u (b i)) (Pairing.solve (b i) (q i)).answer) := by
  let : ∀ i, DecidableEq (b i).x.N.A.ambient := fun i => (b i).x.N.A.ambientEq
  have e := h.visible.exposed
  have res := EqualizerRAM.run (fun i => (b i).x.d) (fun i => Pairing.domain (b i))
    (fun i => (b i).x.B.v) e.count e.width e.budget e.marks
    (fun i => (b i).x.N.A.ambient.subtype_injective.comp (Pairing.injective (b i))) q
    (hl.congr fun i => by rw [Pairing.wiring]; rfl)
    (hr.congr fun i => by rw [Pairing.wiring]; rfl)
  exact res.congr fun i => by rw [Pairing.wiring]; rfl

theorem restrictAction (g : ∀ i, (b i).eligible)
    (hg : Scan.Table Γ (fun i => (b i).perm (g i))) :
    Scan.Table Γ (fun i => Ordered.outer (b i).testMap (b i).panel.d (g i)) :=
  (Letters.slots (b := b) h.visible h.shown).restrict hg
    (fun i => Letters.restrict (b i) ⟨(g i).val,(g i).property.1⟩)

end View

namespace Ready

variable (h : Ready Γ w)
include h

theorem combined : PermList Γ (fun i =>
    (productGenerators (w i).gs (w i).r.projected).map (Pairing.u (w i).b)) :=
  Product.generators (fun i => (w i).b.perm) (fun i => Pairing.v (w i).b)
    (fun i => Pairing.u (w i).b) (fun i => Pairing.left (w i).b)
    (fun i => Pairing.right (w i).b) (fun i => (w i).gs) (fun i => (w i).r.projected)
    (eligible h) h.surface.projection

theorem firstFactor (g : ∀ i, Pairing.G (w i).b)
    (hg : Scan.Table Γ (fun i => Pairing.u (w i).b (g i))) :
    Scan.Table Γ (fun i => (w i).b.perm (g i).1) :=
  (Product.recover (fun i => (w i).b.perm) (fun i => Pairing.v (w i).b)
    (fun i => Pairing.u (w i).b) (fun i => Pairing.left (w i).b)
    (fun i => Pairing.right (w i).b) (fun i => Pairing.faithful (w i).b)
    (fun i => (w i).gs) (fun i => (w i).r.projected) (fun i => (w i).top)
    (fun i => (w i).r.project_top) h.surface.visible.total (eligible h) h.surface.projection).table g hg

theorem movePoint (x : ∀ i, (w i).b.I)
    (hx : Num Γ (fun i => ((w i).b.panel.rank (x i)).val))
    (g : ∀ i, Pairing.G (w i).b)
    (hg : Scan.Table Γ (fun i => Pairing.u (w i).b (g i))) :
    Num Γ (fun i => ((w i).b.panel.rank ((Pairing.ρ (w i).b).act (x i) (g i))).val) := by
  have p := h.surface.restrictAction (fun i => (g i).1) (firstFactor h g hg)
  apply ((p.inv (Rows.size h.surface)).apply (j := fun i => (w i).b.panel.rank (x i)) hx).congr
  intro i
  apply congrArg Fin.val
  apply (w i).b.panel.slot.injective
  exact (Ordered.inverse_apply (w i).b.testMap (w i).b.panel.d (g i).1
    ((w i).b.panel.rank (x i))).trans
    ((congrArg (fun z => ((w i).b.testMap (g i).1).outer⁻¹ z)
      ((w i).b.panel.rank.symm_apply_apply (x i))).trans
      ((w i).b.panel.rank.symm_apply_apply ((Pairing.ρ (w i).b).act (x i) (g i))).symm)

end Ready
end GI.RAM.Auxiliary.SingleExponential.Mixed
