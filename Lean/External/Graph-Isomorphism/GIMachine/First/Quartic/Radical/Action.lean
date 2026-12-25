module

public import GIReduce.Table.Quartic.Prepare
public import GIMachine.First.Affine.Chart.Install

@[expose] public section

/-!
# A uniform numbered action on every perfect column

The enumeration cap is the request scale, which is supplied as a unary
field. The exponent of the proof cutoff varies with the degree but is
never evaluated by the program. Numbering the simple factor, computing
the transporter and applying conjugation use the same formulas at every
degree. No recognition branch occurs.
-/

noncomputable section

namespace GI.RAM.First.Quartic

open Formula GI.Tables GI.Tables.Fixed GI.Tables.Label.Columns GI.RAM.First.Affine.Chart

namespace Chart

def listed (z : Job) := z.smallColumn (Fixed.Quartic.numbered z.w)

theorem listed_eq (r : Rates) (z : Job) :
    (Radical.Column.locate (Fixed.Quartic.locator r z.d) z.step).1 = listed z := rfl

variable {α : Type} {Γ : Context α} (z : α → Job) (h : Seeded Γ z)

include h

theorem order (hP : Num Γ (fun i => GI.Quartic.requestScale (z i).d)) :
    Num Γ (fun i => (z i).w.order) :=
  Seed.sectionOrder (fun i => (z i).step.context) (fun i => (z i).w) h.data.size
    (Seed.relations (fun i => (z i).step.context) h.lower) (Seed.givenRoot z h)
    hP (fun i => Fixed.Quartic.seed_order (z i).w)

variable (g : ∀ i, (z i).x.P) (hg : Scan.Table Γ (fun i => (g i).val))
    (hn : Num Γ (fun i => (z i).w.order))

include hg hn

theorem value (u : ∀ i, Fin ((z i).w.reps.length * (z i).w.order))
    (hu : Num Γ (fun i => (u i).val)) :
    Num Γ (fun i => ((listed (z i)).space.action.act (u i) (g i)).val) := by
  let j := fun i => GI.Tables.Label.Columns.column (u i)
  obtain ⟨hj,hy⟩ := coordinates u hn hu
  obtain ⟨hd,hr⟩ := route orbit z h g hg j hj
  have hp := numbered.action z h hn (fun i => (z i).normalizer (j i) (g i)) hr
    (fun i => (z i).fixed (j i) (g i))
  apply (tagged hn (fun i => (z i).destination (j i) (g i)) hd _
    (hp.apply (j := fun i => point (u i)) hy)).congr
  intro i
  exact congrArg Fin.val (((z i).small_point (Fixed.Quartic.numbered (z i).w)
    (j i) (point (u i)) (g i)).symm.trans
      (congrArg (fun t => (listed (z i)).space.action.act t (g i)) (tag_point _)))

theorem table : Scan.Table Γ (fun i => (listed (z i)).space.action.toPerm (g i)) := by
  let n := fun i => (z i).w.reps.length * (z i).w.order
  have hd : Num Γ n := (count orbit z h).mul hn
  have hi := hg.inv h.data.size
  have hu := value (fun j : Σ i, Fin (n i) => z j.1) (h.liftFin n)
    (fun j => (g j.1)⁻¹) (hi.liftFin n) (hn.liftFin n) Sigma.snd (Num.finIndex Γ n)
  exact Scan.table hd hu

omit hg in
theorem images (K : ∀ i, Node (z i).x) (hk : Image.Given Γ (fun i => (z i).x) K) :
    Num Γ (fun i => (listed (z i)).degree) ∧
    Image.PermList Γ (fun i => (K i).gens.map (listed (z i)).space.action.toPerm) := by
  let m := fun i => (K i).gens.length
  have ht := table (fun j : Σ i, Fin (m i) => z j.1) (h.liftFin m)
    (fun j => (K j.1).gens.get j.2) (gen_entry z K h hk) (hn.liftFin m)
  exact ⟨(count orbit z h).mul hn, Atom.Probe.mapTables (l := fun i => (K i).gens)
    (fun i => ⇑(listed (z i)).space.action.toPerm)
    (Image.Data.count (x := fun i => (z i).x) (l := fun i => (K i).gens) hk) ht⟩

end Chart

end GI.RAM.First.Quartic
