module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Alphabet.Profiles
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Alphabet.Regular
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Address

@[expose] public section

/-!
# Comparing two alphabet entries under an isomorphism

Enumerate the source group in its bounded order. For each element
compare the two membership bits. Agreement on this list is equivalent
to equality of the transported finite sets since the map is bijective.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.Catalogue

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Affine.Chart.Letters (every equivalent)

variable {α : Type} {Γ : Formula.Context α} {x y : α → Catalogue}

theorem Data.member (r : Data Γ x)
    (k : ∀ i, (x i).alpha.Index) (hk : Num Γ (fun i => (k i).val))
    (g : ∀ i, (x i).v.G) (hg : Scan.Table Γ (fun i => (x i).v.act (g i))) :
    Num Γ (fun i => bit (g i ∈ (x i).alpha.points.get (k i))) := by
  apply cases_word (P := fun i => (x i).degree = 0) (bit_isZero r.degree)
  · exact (r.reindex Subtype.val).regular_member (fun i => i.property)
      (fun i => k i.val) (hk.reindex Subtype.val) (fun i => g i.val) (Word.reindex hg Subtype.val)
  exact (r.reindex Subtype.val).natural_member (fun i => i.property)
    (fun i => k i.val) (hk.reindex Subtype.val) (fun i => g i.val) (Word.reindex hg Subtype.val)

theorem transport_iff (x y : Catalogue) (e : x.v.G ≃* y.v.G)
    (u : x.alpha.Index) (v : y.alpha.Index) :
    (∀ t ∈ x.roster, t ∈ x.alpha.points.get u ↔ e t ∈ y.alpha.points.get v) ↔
      v = x.alpha.transport y.alpha e u := by
  have h (t : x.v.G) : e t ∈ y.alpha.points.get (x.alpha.transport y.alpha e u) ↔
      t ∈ x.alpha.points.get u := by
    rw [x.alpha.transported,Finset.mem_map]
    constructor
    · rintro ⟨s,hs,he⟩
      exact (e.injective he) ▸ hs
    exact fun ht => ⟨t,ht,rfl⟩
  constructor
  · intro ha
    apply y.alpha.nodup.injective_get
    ext t
    obtain ⟨g,rfl⟩ := e.surjective t
    exact (ha g (x.roster_mem g)).symm.trans (h g).symm
  rintro rfl t _
  exact (h t).symm

namespace Data

variable (r : Data Γ x) (s : Data Γ y)
    (e : ∀ i, (x i).v.G ≃* (y i).v.G)
    (he : PermList Γ (fun i => (x i).roster.map (fun t => (y i).v.act (e i t))))

include r s he

theorem test_image (u : ∀ i, (x i).alpha.Index) (v : ∀ i, (y i).alpha.Index)
    (hu : Num Γ (fun i => (u i).val)) (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => bit (v i = (x i).alpha.transport (y i).alpha (e i) (u i))) := by
  let l := fun i => (x i).roster
  let n := fun i => (l i).length
  have hn := Atom.Probe.count (l := l) (f := fun i => (x i).v.act) r.roster
  have h₁ := Atom.Probe.entries (l := l) (f := fun i => (x i).v.act) r.roster r.length
  have h₂ := Atom.Probe.entries (l := l) (f := fun i t => (y i).v.act (e i t)) he s.length
  have h := equivalent ((r.liftFin n).member (fun z => u z.1) (hu.liftFin n)
    (fun z => (l z.1).get z.2) h₁)
    ((s.liftFin n).member (fun z => v z.1) (hv.liftFin n) (fun z => e z.1 ((l z.1).get z.2)) h₂)
  exact (every (l := l) (p := fun i t => t ∈ (x i).alpha.points.get (u i) ↔
    e i t ∈ (y i).alpha.points.get (v i)) hn h).congr
    (fun i => congrArg bit (propext (transport_iff (x i) (y i) (e i) (u i) (v i))))

theorem transport (u : ∀ i, (x i).alpha.Index) (hu : Num Γ (fun i => (u i).val)) :
    Num Γ (fun i => ((x i).alpha.transport (y i).alpha (e i) (u i)).val) := by
  let n := fun i => (y i).alpha.points.length
  exact locate s.size _ ((r.liftFin n).test_image (s.liftFin n) (fun z => e z.1) (he.liftFin n)
    (fun z => u z.1) Sigma.snd (hu.liftFin n) (Num.finIndex Γ n))

end Data
end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.Catalogue
