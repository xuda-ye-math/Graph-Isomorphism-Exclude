module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cut.Anchor

@[expose] public section

/-!
# Reading every row branch in its actual enumeration order
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open ShortRead

namespace Batch

variable (b : Batch)

abbrev branches (j : b.x.I) := b.x.N.A.branches b.x.N.η b.roll b.i j b.actual

def offset (g : b.x.N.L) (r : b.stab) : GeneratorCoset b.x.N.L :=
  ⟨b.kernel.map b.stab.subtype,r.val * g⟩

set_option maxHeartbeats 800000 in
theorem enum (j : b.x.I) :
    b.branches j = match b.anchor j with
    | none => []
    | some g => b.reps.map (b.offset g) := by
  unfold branches Layout.branches Family.cutBranches branchCosets anchor
  split
  · rename_i he
    split
    · rfl
    rename_i he'
    cases he.symm.trans he'
  · rename_i he
    split
    · rename_i he'
      cases he.symm.trans he'
    rename_i g he'
    have hg := Option.some.inj (he.symm.trans he')
    subst g
    rfl

theorem empty (j : b.x.I) (e : b.anchor j = none) : b.branches j = [] := by
  rw [b.enum j, e]

theorem success (j : b.x.I) (g : b.x.N.L) (e : b.anchor j = some g) :
    b.branches j = b.reps.map (b.offset g) := by
  rw [b.enum j, e]

end Batch

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

namespace Surface

variable (h : Surface Γ b)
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

variable (j : ∀ i, (b i).x.I)
    (u : Shown Γ (fun i => board (b i).x.a) (fun i => (b i).roll.atRow (j i)))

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
    have u' : Shown (Γ.reindex e) (fun i => board (b (e i)).x.a)
        (fun i => (b (e i)).roll.atRow (j (e i))) := u.reindex e
    have w := (h.pull e id (Δ := Γ.reindex e) (fun _ _ => rfl)).found
      (fun i => j (e i)) u' (fun i => i.property)
    exact w

end Surface

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

