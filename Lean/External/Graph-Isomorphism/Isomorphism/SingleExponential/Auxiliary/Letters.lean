module

public import Isomorphism.SingleExponential.Auxiliary.Transversal
public import Isomorphism.SingleExponential.Auxiliary.Small
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Listed

@[expose] public section

/-!
# Reading the action on the batch

The slot numbers are read in the original order by filtering the position
list. The ambient numbering also contains a suffix of regular orbits.
The restriction below never scans that suffix for additional letters.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image GI.Faithful
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Equalizer GI.Position.Batches.Mixed
open EqualizerRAM

namespace Letters

variable (b : Cut.Batch)

abbrev d := b.x.N.R.listedDomain b.I

def embed : Fin (Fintype.card b.I) ↪ Fin b.x.a.width where
  toFun l := Fin.castAdd b.x.B.b (Ordered.number b.x.d (Ordered.slot (d b) l).val)
  inj' _ _ h := by
    apply (Ordered.slot (d b)).injective
    apply Subtype.ext
    apply (Ordered.number b.x.d).injective
    apply Fin.ext
    exact congrArg (fun j : Fin b.x.a.width => j.val) h

theorem offsets_eq :
    offsets (embed b) = (b.x.N.R.listed b.I).map (fun i => (Ordered.number b.x.d i.val).val) := by
  change _ = (d b).points.map _
  rw [← Ordered.listing,List.map_map]
  rfl

theorem restrict (g : b.M) (j : Fin (Fintype.card b.I)) :
    b.f g (embed b j) =
      embed b (Ordered.outer (trim b.x.N.A.action b.I) (d b) g j) := by
  change cover b.x.d b.x.N.R.domain b.x.B.v g.val
    (Fin.castAdd b.x.B.b (Ordered.number b.x.d (Ordered.slot (d b) j).val)) = _
  rw [left]
  apply congrArg (Fin.castAdd b.x.B.b)
  apply (Ordered.slot b.x.d).injective
  rw [Ordered.outer_apply]
  change _ = (Ordered.number b.x.d).symm (Ordered.number b.x.d _)
  rw [Equiv.symm_apply_apply,Ordered.outer_apply]
  exact congrArg (b.x.N.A.action g.val).outer ((Ordered.number b.x.d).symm_apply_apply _)

theorem slots {α : Type} {Γ : Context α} {b : α → Cut.Batch}
    (h : Prime.Visible Γ (fun i => (b i).x))
    (hs : Cover.Shown Γ (fun i => Cover.board (b i).x.a) (fun i => (b i).I)) :
    Slots Γ (fun i => embed (b i)) := by
  apply Slots.ofWord h.total
  exact (Cover.listed (a := fun i => (b i).x.a) hs).congr fun i =>
    congrArg Codec.nat.list.put (offsets_eq _).symm

end Letters

variable {α : Type} {Γ : Context α} {s : α → Slice} {t : α → Task}

theorem Visible.access (h : Visible Γ t)
    (hd : Num Γ (fun i => (t i).job.degree))
    (hb : ∃ b : α → ℕ, Num Γ b ∧ ∀ i, 2 ^ (t i).job.degree ≤ b i)
    (hg : PermList Γ (fun i => (t i).gens.map (t i).job.numberedAction)) :
    Access Γ (fun i => (t i).job) :=
  ⟨h.size,hd,hb,h.generators,hg,Span.exposed h.seen h.faithful,h.seen.n,h.source,
    h.transported,h.seen.coeffAt,fun e k he g => h.seen.actionAt e k he (fun i => (g i).val)⟩

namespace Display

variable (h : Display Γ s)
include h

theorem numbered :
    PermList Γ (fun i => (s i).gens.map ((s i).request 1).job.numberedAction) := by
  let n := fun i => (s i).gens.length
  have w := Atom.Probe.entries (l := fun i => (s i).gens) (f := fun i => (s i).u)
    h.pure h.visible.total
  apply Atom.Probe.mapTables (l := fun i => (s i).gens)
  · exact Atom.Probe.count (f := fun i => (s i).u) h.pure
  apply ((Letters.slots (b := fun i => (s i).b) h.visible h.shown).liftFin n).restrict w
  exact fun z => Letters.restrict (s z.1).b ((s z.1).inclusion ((s z.1).gens.get z.2))

theorem access :
    Access (Γ.bindFin fun i => (s i).reps.length)
      (fun z => ((s z.1).request ((s z.1).reps.get z.2)).job) := by
  let m := fun i => (s i).reps.length
  have u := Letters.slots (b := fun i => (s i).b) h.visible h.shown
  obtain ⟨b,hb,le⟩ := h.visible.exposed.budget
  apply h.requests.access (u.count.liftFin m) _ (Word.liftFin h.numbered m)
  refine ⟨_,hb.liftFin m,fun z => Nat.le_trans (Nat.pow_le_pow_right (by decide) ?_)
    (le z.1)⟩
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

end Display
end GI.RAM.Auxiliary.SingleExponential.Mixed
