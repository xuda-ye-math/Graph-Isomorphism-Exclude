module

public import Isomorphism.LogSquared.LightRAM.Kernel
public import Isomorphism.SingleExponential.Auxiliary.Branches

@[expose] public section

/-! # Projecting stabilizers and printing the cosets in traversal order -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open GI.RAM.Auxiliary.SingleExponential
open Formula First First.Image First.Quartic First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position.Batches GI.Position.Batches.Mixed Mixed.Cover
open GI.RAM.First.Affine.Chart ShortRead

namespace View

variable {aux : Solver} {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → RowCut}

section

variable (h : View aux Γ b)
include h

theorem rows_equal : Seed.Matches Γ (fun i => (b i).roll.action) (fun i => (b i).i)
    (fun i => (b i).x.act) := by
  intro β Δ e k he g z hg hz
  have hm := sameImages (a := fun i => (b i).x.x) (I := fun i => (b i).I) h.shown Δ e k he g z hg hz
  exact hm.congr fun _ => congrArg bit (propext (RowCut.images ..).symm)

theorem reach : PermList Γ (fun i => (b i).reach.map (b i).x.act) := by
  have n := Archive.Visible.count h.visible.panel.rows
  have size : Num Γ (fun i => Fintype.card (b i).roll.Index) :=
    n.congr (fun i => (Fintype.card_fin _).symm)
  exact Seed.stages (fun i => (b i).roll.action) (fun i => (b i).i)
    (fun i => (b i).x.act) (fun i => (b i).actual) h.visible.total size h.visible.data.actual
    (fun _ => Sift.orbitReps_length _ _ _) h.rows_equal

theorem stable : PermList Γ (fun i => (b i).stable.map (b i).u) := by
  have w := LabelScheme.Schreier.list (ρ := fun i => (b i).roll.action)
    (x := fun i => (b i).i) (f := fun i => (b i).x.act) h.rows_equal h.visible.total
    (fun i => (b i).reach) h.reach (fun i => (b i).actual) h.visible.data.actual
  exact Word.congr w fun i => congrArg (Codec.permutation _).list.put (b i).stable_image.symm

theorem reps : PermList Γ (fun i => (b i).reps.map (b i).u) :=
  Solvable.Selection.tails_word (fun i => (b i).H) (fun i => (b i).u)
    (fun i => (b i).stable) (fun i => (b i).testKernel) (fun i => (b i).kernel_iff)
    h.visible.total h.bound h.stable
    (fun i => (b i).x.N.A.row_index (b i).x.N.η (b i).roll (b i).i) h.equal

set_option maxHeartbeats 2500000 in
theorem generators : PermList Γ (fun i => (b i).kernel.map (b i).u) := by
  have hs := Solvable.Selection.small_word (fun i => (b i).H) (fun i => (b i).u)
    (fun i => (b i).stable) (fun i => (b i).testKernel) (fun i => (b i).kernel_iff)
    h.visible.total h.bound h.stable
    (fun i => (b i).x.N.A.row_index (b i).x.N.η (b i).roll (b i).i) h.equal
  exact hs

end

section

variable (h : View aux Γ b)
include h

theorem inside : PermList Γ (fun i => (b i).inside.map (b i).inner) :=
  Word.congr h.generators fun i => congrArg (Codec.permutation _).list.put (b i).numbered.symm

theorem projectOne (g : ∀ i, (b i).H)
    (hg : Scan.Table Γ (fun i => (b i).inner (g i))) :
    Scan.Table Γ (fun i => (b i).x.amb ((b i).remainder (g i)).val) :=
  h.projected g hg

theorem each (l : ∀ i, List (b i).H) (hl : PermList Γ (fun i => (l i).map (b i).inner)) :
    Scan.Table (Γ.bindFin fun i => (l i).length) (fun z =>
      (b z.1).x.amb ((b z.1).remainder ((l z.1).get z.2)).val) := by
  let n := fun i => (l i).length
  have rows := Atom.Probe.entries (l := l) (f := fun i => (b i).inner) hl h.visible.total
  exact (h.liftFin n).projectOne (fun z => (l z.1).get z.2) rows

theorem projection :
    PermList Γ (fun i => (b i).next.map ((b i).x.actualParent (b i).i)) := by
  let s := fun i => (b i).inside
  have w := Atom.Probe.mapTables (Γ := Γ) (l := s) (fun i g => (b i).x.amb ((b i).remainder g).val)
    (Atom.Probe.count (l := s) (f := fun i => (b i).inner) h.inside)
    (h.each s h.inside)
  exact Word.congr w fun i => congrArg (Codec.permutation _).list.put (b i).projected.symm

theorem actual :
    PermList Γ (fun i => ((b i).x.childR (b i).i).actual.map ((b i).x.childAct (b i).i)) :=
  h.visible.actualStep (fun i => (b i).i) h.shown h.projection

theorem ambient :
    PermList Γ (fun i => ((b i).x.childR (b i).i).ambient.map ((b i).x.childAmb (b i).i)) :=
  h.visible.ambientStep (fun i => (b i).i) h.shown

end

section

variable (h : View aux Γ b)
include h


theorem paths : Num Γ (fun i => (b i).reach.length) :=
  Atom.Probe.count (l := fun i => (b i).reach) (f := fun i => (b i).x.act) h.reach

variable (j : ∀ i, (b i).x.Index)
    (u : Shown Γ (fun i => board (b i).x.x) (fun i => (b i).roll.atRow (j i)))

include u

theorem accepts (g : ∀ i, (b i).x.N.L) (hg : Scan.Table Γ (fun i => (b i).x.act (g i))) :
    Num Γ (fun i => bit ((b i).accepts (j i) (g i) = true)) := by
  have w := Cover.moved (a := fun i => (b i).x.x) (I := fun i => (b i).I) h.shown g hg
  apply (Shown.equal w u).congr
  intro i
  exact congrArg bit (propext ((decide_eq_true_iff.trans ((b i).hit (g i) (j i))).symm))

theorem choices :
    Num (Γ.bindFin fun i => (b i).reach.length) (fun z =>
      bit ((b z.1).accepts (j z.1) ((b z.1).reach.get z.2) = true)) := by
  let n := fun i => (b i).reach.length
  have w := Atom.Probe.entries (l := fun i => (b i).reach)
    (f := fun i => (b i).x.act) h.reach h.visible.total
  exact (h.liftFin n).accepts (fun z => j z.1) (u.liftFin n)
    (fun z => (b z.1).reach.get z.2) w

theorem missing : Num Γ (fun i => bit ((b i).anchor (j i) = none)) :=
  find_none (l := fun i => (b i).reach) (q := fun i => (b i).accepts (j i))
    h.paths (h.choices j u)

theorem anchor (g : ∀ i, (b i).x.N.L) (hg : ∀ i, (b i).anchor (j i) = some (g i)) :
    Scan.Table Γ (fun i => (b i).x.act (g i)) := by
  obtain ⟨k,hk,eq⟩ := find_some (l := fun i => (b i).reach) (q := fun i => (b i).accepts (j i))
    h.paths (h.choices j u) hg
  have w := Atom.Probe.get (l := fun i => (b i).reach) (f := fun i => (b i).x.act)
    h.reach h.visible.total (i := k) hk
  exact Word.congr w fun i => by dsimp only; rw [eq i]

end

section

variable (h : View aux Γ b)
include h


omit h in
private theorem projected_offset {L : Type} [Group L] {m : ℕ} (v : L →* GI.Faithful.Perm m)
    (H : Subgroup L) (l : List H) (r : H) (g : L) :
    (Codec.permutation m).list.put (l.map (v.comp H.subtype)) ++
        (Codec.permutation m).put (v r.val * v g) =
      Pullback.coset v ⟨l.map H.subtype,r.val*g⟩ := by
  dsimp only [Pullback.coset,GeneratorCoset.project]
  rw [List.map_map,map_mul]
  rfl

theorem offset (g : ∀ i, (b i).x.N.L) (r : ∀ i, (b i).stab)
    (hg : Scan.Table Γ (fun i => (b i).x.act (g i)))
    (hr : Scan.Table Γ (fun i => (b i).u (r i))) :
    Word Γ (fun i => Pullback.coset (b i).x.act ((b i).offset (g i) (r i))) := by
  apply (Word.append h.generators (hr.mul hg h.visible.total)).congr
  intro i
  exact projected_offset (b i).x.act (b i).stab (b i).kernel (r i) (g i)

theorem offsets (g : ∀ i, (b i).x.N.L) (hg : Scan.Table Γ (fun i => (b i).x.act (g i))) :
    Archive.Visible Γ (fun i => Pullback.coset (b i).x.act)
      (fun i => (b i).reps.map ((b i).offset (g i))) := by
  let n := fun i => (b i).reps.length
  have rows := Atom.Probe.entries (l := fun i => (b i).reps) (f := fun i => (b i).u)
    h.reps h.visible.total
  exact Archive.map (fun i => (b i).reps) (fun i => (b i).offset (g i))
    (Atom.Probe.count (l := fun i => (b i).reps) (f := fun i => (b i).u) h.reps)
    ((h.liftFin n).offset (fun z => g z.1) (fun z => (b z.1).reps.get z.2) (hg.liftFin n) rows)

variable (j : ∀ i, (b i).x.Index)
    (u : Shown Γ (fun i => board (b i).x.x) (fun i => (b i).roll.atRow (j i)))

include u

theorem found (e : ∀ i, (b i).anchor (j i) ≠ none) :
    Archive.Visible Γ (fun i => Pullback.coset (b i).x.act) (fun i => (b i).branches (j i)) := by
  choose g eq using fun i => Option.ne_none_iff_exists'.mp (e i)
  exact Archive.Visible.congr (h.offsets g (h.anchor j u g eq))
    fun i => ((b i).success (j i) (g i) (eq i)).symm

theorem branches :
    Archive.Visible Γ (fun i => Pullback.coset (b i).x.act) (fun i => (b i).branches (j i)) := by
  unfold Archive.Visible Archive.Records
  apply cases_word (h.missing j u)
  · apply (Word.const _ (Replay.receipts [])).congr
    intro i
    dsimp only
    rw [(b i.val).empty (j i.val) i.property,List.map_nil,List.map_nil]
  · let e := @Subtype.val α (fun i => (b i).anchor (j i) ≠ none)
    have u' : Shown (Γ.reindex e) (fun i => board (b (e i)).x.x)
        (fun i => (b (e i)).roll.atRow (j (e i))) := u.reindex e
    have w := (h.pull e id (Δ := Γ.reindex e) (fun _ _ => rfl)).found
      (fun i => j (e i)) u' (fun i => i.property)
    exact w

end

end View

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
