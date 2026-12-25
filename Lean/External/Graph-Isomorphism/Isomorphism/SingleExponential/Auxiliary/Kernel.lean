module

public import Isomorphism.SingleExponential.Auxiliary.Product
public import Isomorphism.SingleExponential.Auxiliary.Win
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cut.Projected
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Mail.Packet

@[expose] public section

/-!
# Batch cuts from subgroup generators

A row stabilizer element belongs to the observation kernel exactly when
its ambient image lies in the independent product. Testing membership and
reading its factors use paired sifting. This also works for a trivial
product or a trivial projected group.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image GI.Faithful
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Equalizer GI.Position.Batches.Mixed
open EqualizerRAM First.Affine.Chart

namespace Kernel

variable (b : Cut.Batch)

abbrev s := b.x.groupGenerators b.i
abbrev t := internalGenerators b.K b.independent b.complete
abbrev v := b.x.amb.comp b.K.subtype
abbrev list := productGenerators (s b) (t b)

theorem top_left : listGroup (s b) = ⊤ := b.x.N.R.batchList_top b.I
theorem top_right : listGroup (t b) = ⊤ := internalGenerators_top _ _ _
theorem top : listGroup (list b) = ⊤ := BudgetTest.product_top _ _ (top_left b) (top_right b)

abbrev combine : b.M × b.K →* b.x.N.A.ambient :=
  Coupling.product b.M.subtype b.K.subtype (b.x.N.A.batch_commute b.I)

abbrev f := b.x.amb.comp (combine b)

theorem injective : Function.Injective (f b) := by
  apply (ambient_faithful b.x.N.R b.x.B.v).comp
  intro a d e
  have h := b.x.N.A.unique b.I (v := a.2) (u := d.2) (m := a.1) (n := d.1) e
  exact Prod.ext h.2 h.1

theorem left (g : b.M) : f b (g,1) = b.f g :=
  congrArg b.x.amb (one_mul _)

theorem right (g : b.K) : f b (1,g) = v b g :=
  congrArg b.x.amb (mul_one _)

abbrev pair (g : b.H) : b.M × b.K := (b.part g,b.remainder g)

theorem lift (g : b.H) : f b (pair b g) = b.u g.val :=
  congrArg b.x.amb
    (b.x.N.A.factorization b.I b.lift (b.x.N.A.rowStable b.x.N.η b.roll b.i) g)

theorem member (g : b.stab) :
    b.u g ∈ listGroup ((list b).map (f b)) ↔ g ∈ b.H := by
  rw [listGroup_map,top,Subgroup.map_top]
  constructor
  · rintro ⟨⟨m,k⟩,he⟩
    exact Cut.observed b.x.N.A b.I b.lift (b.x.N.A.rowStable b.x.N.η b.roll b.i) g m k
      (ambient_faithful b.x.N.R b.x.B.v he)
  · intro h
    exact ⟨pair b ⟨g,h⟩,lift b ⟨g,h⟩⟩

end Kernel

variable {α : Type} {Γ : Context α} {b : α → Cut.Batch}

structure View (Γ : Context α) (b : α → Cut.Batch) : Prop where
  visible : Prime.Visible Γ (fun i => (b i).x)
  shown : Cover.Shown Γ (fun i => Cover.board (b i).x.a) (fun i => (b i).I)
  bound : Num Γ (fun i => 48^(b i).I.card)
  charge : Num Γ (fun i => 2^BudgetTest.charge (b i).I.card (b i).x.B.t)
  regular : ∀ i, Anchored (b i).x.N.R.domain
  faithful : ∀ i, Span.Faithful (b i).x
  genuine : ∀ i, Mail.Genuine (b i).x

namespace View

variable (h : View Γ b)
include h

theorem pull {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) : View Δ (b ∘ e) :=
  ⟨h.visible.pull e k he,h.shown.pull e k he,h.bound.pull e k he,h.charge.pull e k he,
    fun i => h.regular (e i),fun i => h.faithful (e i),fun i => h.genuine (e i)⟩

theorem liftFin (m : α → ℕ) : View (Γ.bindFin m) (b ∘ Sigma.fst) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem reindex {β : Type} (e : β → α) : View (Γ.reindex e) (b ∘ e) :=
  h.pull e id (fun _ _ => rfl)

theorem batch : PermList Γ (fun i => (Kernel.s (b i)).map (b i).f) :=
  h.visible.groupGenerators (fun i => (b i).i) h.shown

theorem complement : PermList Γ (fun i => (Kernel.t (b i)).map (Kernel.v (b i))) :=
  Word.congr (h.visible.independent _ h.shown) fun _ =>
    congrArg (Codec.permutation _).list.put (Prime.internal_map _ _ _ _).symm

theorem product : PermList Γ (fun i => (Kernel.list (b i)).map (Kernel.f (b i))) :=
  Product.generators (fun i => (b i).f) (fun i => Kernel.v (b i)) (fun i => Kernel.f (b i))
    (fun i => Kernel.left (b i)) (fun i => Kernel.right (b i))
    (fun i => Kernel.s (b i)) (fun i => Kernel.t (b i)) h.batch h.complement

theorem kernel (g : ∀ i, (b i).stab) (hg : Scan.Table Γ (fun i => (b i).u (g i))) :
    Num Γ (fun i => bit (g i ∈ (b i).H)) :=
  (h.product.member hg h.visible.total).congr fun _ => congrArg bit (propext (Kernel.member ..))

theorem equal : Seed.Matches Γ (fun i => cosets (b i).H)
    (fun _ => QuotientGroup.mk 1) (fun i => (b i).u) := by
  intro β Δ e r he g z hg hz
  have p := h.pull e r he
  have hn := p.visible.total
  have wt : Scan.Table Δ (fun i => (b (e i)).u (g i * (z i)⁻¹)) :=
    Word.congr (hg.mul (hz.inv hn) hn) fun _ => by dsimp only; erw [map_mul,map_inv]; rfl
  exact (p.kernel (fun i => g i * (z i)⁻¹) wt).congr
    fun _ => congrArg bit (propext (cosets_iff ..).symm)

theorem factor (g : ∀ i, (b i).H)
    (hg : Scan.Table Γ (fun i => (b i).u (g i).val)) :
    Scan.Table Γ (fun i => (b i).f ((b i).part (g i))) := by
  have hc := Product.recover (fun i => (b i).f) (fun i => Kernel.v (b i))
    (fun i => Kernel.f (b i)) (fun i => Kernel.left (b i)) (fun i => Kernel.right (b i))
    (fun i => Kernel.injective (b i)) (fun i => Kernel.s (b i)) (fun i => Kernel.t (b i))
    (fun i => Kernel.top_left (b i)) (fun i => Kernel.top_right (b i))
    h.visible.total h.batch h.complement
  exact hc.table (fun i => Kernel.pair (b i) (g i))
    (Word.congr hg fun i => congrArg (Codec.permutation _).put (Kernel.lift (b i) (g i)).symm)

theorem projected (g : ∀ i, (b i).H)
    (hg : Scan.Table Γ (fun i => (b i).u (g i).val)) :
    Scan.Table Γ (fun i => (b i).x.amb ((b i).remainder (g i)).val) := by
  apply Word.congr (hg.mul ((h.factor g hg).inv h.visible.total) h.visible.total)
  intro i
  change _ = (Codec.permutation _).put ((b i).x.amb
    ((b i).lift (g i).val * ((b i).part (g i)).val⁻¹))
  rw [map_mul,map_inv]
  rfl

end View
end GI.RAM.Auxiliary.SingleExponential.Mixed
