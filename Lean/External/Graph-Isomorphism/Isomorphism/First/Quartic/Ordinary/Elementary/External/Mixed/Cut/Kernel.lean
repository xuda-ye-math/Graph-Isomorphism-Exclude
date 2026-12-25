module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cut.Batch

@[expose] public section

/-!
# Testing the cut and computing its actual projection without signs
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.First.Affine.Chart

namespace Batch

variable (b : Batch)

abbrev independent := b.x.N.A.independent b.x.N.R.domain b.x.N.R.positions b.x.N.R.ambient b.I

theorem complete : listGroup b.independent = b.K :=
  b.x.N.A.independent_group _ _ _ b.x.N.R.complete b.x.N.R.ambient_top b.I

theorem found (g : b.stab) :
    (b.ys.find? (b.test g)).isSome ↔ g ∈ b.H := by
  simp only [List.find?_isSome,b.split,b.test_iff]

end Batch

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

namespace Surface

variable (h : Surface Γ b)
include h

theorem count : Num Γ (fun i => (b i).ys.length) :=
  Atom.Probe.count (l := fun i => (b i).ys) (f := fun i => (b i).f) h.elements

theorem difference (g : ∀ i, (b i).stab) (m : ∀ i, (b i).M)
    (hg : Scan.Table Γ (fun i => (b i).u (g i)))
    (hm : Scan.Table Γ (fun i => (b i).f (m i))) :
    Scan.Table Γ (fun i => (b i).x.amb ((b i).lift (g i) * (m i).val⁻¹)) := by
  apply Word.congr (hg.mul (hm.inv h.visible.total) h.visible.total)
  intro i
  dsimp only
  erw [map_mul,map_inv]
  rfl

theorem fits (g : ∀ i, (b i).stab) (m : ∀ i, (b i).M)
    (hg : Scan.Table Γ (fun i => (b i).u (g i)))
    (hm : Scan.Table Γ (fun i => (b i).f (m i))) :
    Num Γ (fun i => bit ((b i).test (g i) (m i) = true)) := by
  have hs : PermList Γ (fun i => (b i).independent.map (b i).x.amb) :=
    h.visible.independent _ h.shown
  apply (hs.member (h.difference g m hg hm) h.visible.total).congr
  intro i
  rw [listGroup_map,(b i).complete,Subgroup.mem_map_iff_mem
    (EqualizerRAM.ambient_faithful _ _),(b i).test_iff]
  rfl

theorem scan (g : ∀ i, (b i).stab)
    (hg : Scan.Table Γ (fun i => (b i).u (g i))) :
    Num (Γ.bindFin fun i => (b i).ys.length) (fun z =>
      bit ((b z.1).test (g z.1) ((b z.1).ys.get z.2) = true)) := by
  let n := fun i => (b i).ys.length
  exact (h.liftFin n).fits (fun z => g z.1) (fun z => (b z.1).ys.get z.2)
    (hg.liftFin n) (Atom.Probe.entries (l := fun i => (b i).ys)
      (f := fun i => (b i).f) h.elements h.visible.total)

theorem kernel (g : ∀ i, (b i).stab)
    (hg : Scan.Table Γ (fun i => (b i).u (g i))) :
    Num Γ (fun i => bit (g i ∈ (b i).H)) := by
  apply (bit_not (find_none (l := fun i => (b i).ys)
    (q := fun i => (b i).test (g i)) h.count (h.scan g hg))).congr
  intro i
  rw [← (b i).found,Option.isSome_iff_ne_none]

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
  obtain ⟨j,hj,eq⟩ := find_some (l := fun i => (b i).ys)
    (q := fun i => (b i).test (g i).val) h.count
    (h.scan (fun i => (g i).val) hg) (fun i => (b i).chosen (g i))
  have el := Atom.Probe.get (l := fun i => (b i).ys) (f := fun i => (b i).f)
    h.elements h.visible.total (i := j) hj
  exact Word.congr el fun i => by dsimp only; rw [eq i]

theorem projected (g : ∀ i, (b i).H)
    (hg : Scan.Table Γ (fun i => (b i).u (g i).val)) :
    Scan.Table Γ (fun i => (b i).x.amb ((b i).remainder (g i)).val) :=
  h.difference (fun i => (g i).val) (fun i => (b i).part (g i)) hg (h.factor g hg)

end Surface

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

