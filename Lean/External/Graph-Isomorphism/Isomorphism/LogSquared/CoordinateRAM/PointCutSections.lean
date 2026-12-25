module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutTails
public import Isomorphism.LogSquared.CoordinateRAM.PointCutAnchor

@[expose] public section

/-! # Enumerate exactly the cut sections of each ordered pair of short masks -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

namespace CutRow
variable {b : α → CutRow}
section
variable (b : CutRow)
def branches (j : b.a.ShortRow b.r) := sections b.a.D (namedMap b.a.D b.a.upper.subtype) b.k j b.s

def offset (g : b.a.fixedGroup) (r : b.stab) : GeneratorCoset b.a.fixedGroup :=
  ⟨b.kernel.map b.stab.subtype,r.val * g⟩

set_option maxHeartbeats 800000 in
theorem enum (j : b.a.ShortRow b.r) :
    b.branches j = match b.anchor j with
    | none => []
    | some g => b.reps.map (b.offset g) := by
  unfold branches sections Family.cutBranches branchCosets
  rw [show b.anchor j = anchorRow b.s b.act b.k j from rfl]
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

theorem empty (j : b.a.ShortRow b.r) (e : b.anchor j = none) : b.branches j = [] := by
  rw [b.enum j, e]

theorem success (j : b.a.ShortRow b.r) (g : b.a.fixedGroup) (e : b.anchor j = some g) :
    b.branches j = b.reps.map (b.offset g) := by
  rw [b.enum j, e]

end


namespace ScanCut

variable (h : ScanCut Γ b)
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

omit h in
private theorem pack {G : α → Type} [∀ i, Group (G i)] {m : α → ℕ}
    (f : ∀ i, G i →* Perm (m i)) (H : ∀ i, Subgroup (G i))
    (l t : ∀ i, List (H i)) (g : ∀ i, G i)
    (hm : Num Γ m) (hl : PermList Γ (fun i => (l i).map ((f i).comp (H i).subtype)))
    (ht : PermList Γ (fun i => (t i).map ((f i).comp (H i).subtype)))
    (hg : Scan.Table Γ (fun i => f i (g i))) :
    Archive.Visible Γ (fun i => Pullback.coset (f i))
      (fun i => (t i).map fun r => ⟨(l i).map (H i).subtype,r.val*g i⟩) := by
  let u := fun i => (f i).comp (H i).subtype
  let n := fun i => (t i).length
  have rows := Atom.Probe.entries (l := t) (f := fun i => ⇑(u i)) ht hm
  refine Archive.map (f := fun i => Pullback.coset (f i)) t
    (fun i r => ⟨(l i).map (H i).subtype,r.val*g i⟩)
    (Atom.Probe.count (l := t) (f := fun i => ⇑(u i)) ht) ?_
  apply (Word.append (Word.liftFin hl n)
    (rows.mul (hg.liftFin n) (hm.liftFin n))).congr
  exact fun z => projected_offset (f z.1) (H z.1) (l z.1) ((t z.1).get z.2) (g z.1)

theorem offsets (g : ∀ i, (b i).a.fixedGroup) (hg : Scan.Table Γ (fun i => (b i).f (g i))) :
    Archive.Visible Γ (fun i => Pullback.coset (b i).f)
      (fun i => (b i).reps.map ((b i).offset (g i))) :=
  pack (fun i => (b i).f) (fun i => (b i).stab) (fun i => (b i).kernel)
    (fun i => (b i).reps) g h.names.total h.lists.2 h.lists.1 hg

variable (j : ∀ i, (b i).a.ShortRow (b i).r)
    (u : LightMask Γ (fun i => (b i).a) (fun i => (j i).val))

include u

theorem found (e : ∀ i, (b i).anchor (j i) ≠ none) :
    Archive.Visible Γ (fun i => Pullback.coset (b i).f) (fun i => (b i).branches (j i)) := by
  choose g eq using fun i => Option.ne_none_iff_exists'.mp (e i)
  exact Archive.Visible.congr (h.offsets g ((h.toDisplay.locate j u).2 g eq))
    fun i => ((b i).success (j i) (g i) (eq i)).symm

omit h u in
private theorem whenPresent {Y : α → Type} (f : ∀ i, Y i → Bits) (l : ∀ i, List (Y i))
    (P : α → Prop) (d : Num Γ (fun i => bit (P i))) (no : ∀ i, P i → l i = [])
    (yes : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      (∀ i, ¬ P (e i)) → Archive.Visible Δ (fun i => f (e i)) (fun i => l (e i))) :
    Archive.Visible Γ f l := by
  unfold Archive.Visible Archive.Records
  apply cases_word d
  · apply (Word.const _ (Replay.receipts [])).congr
    intro i
    dsimp only
    rw [no i.val i.property,List.map_nil,List.map_nil]
  · let e := @Subtype.val α (fun i => ¬ P i)
    exact yes (e := e) (Δ := Γ.reindex e) ⟨id,fun _ _ => rfl⟩ (fun i => i.property)

theorem branches :
    Archive.Visible Γ (fun i => Pullback.coset (b i).f) (fun i => (b i).branches (j i)) := by
  refine whenPresent (fun i => Pullback.coset (b i).f) (fun i => (b i).branches (j i))
    (fun i => (b i).anchor (j i) = none) (h.toDisplay.locate j u).1
    (fun i => (b i).empty (j i)) ?_
  intro β Δ e inc ne
  have d : ScanCut Δ (fun i => b (e i)) := h.pull inc
  exact d.found (fun i => j (e i)) (Word.pull u e inc.port inc.value) ne

end ScanCut

end CutRow

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
