module

public import Isomorphism.LogSquared.QuotientRAM.MapForward
public import Isomorphism.LogSquared.CoordinateRAM.Recognize
public import Isomorphism.LogSquared.CoordinateRAM.LetterFrame
public import Isomorphism.Enumeration.Chief.Across
public import GIMachine.First.Atom.Grow.Closure

@[expose] public section

/-! # Natural letters on an arbitrary alternating section -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.Alphabet
open GI.LogSquared.QuotientChief
open GI.LogSquared.Wide.Wire.CoordinatePlay (large)
open GI.Tables.Fixed.Recognition
open GI.RAM.First.Affine.Chart
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m k : ℕ} (c : Cover (Fin m))


/-- The upstairs group can have completely unrelated composition factors. -/
theorem embeds [IsSimpleGroup c.denote] : EmbedsSym m c.denote := by
  have h : EmbedsSym m c.group := ⟨c.group.subtype, Subtype.val_injective⟩
  exact (GammaHat.of_surjective _ c.project_surjective h.gammaHat).simple

theorem size (hv : large c.denote) :
    ∃ j, 9 ≤ j ∧ j ≤ m ∧ Nonempty (c.denote ≃* alternatingGroup (Fin j)) := by
  obtain ⟨j,hj,⟨f⟩⟩ := hv
  have := alternatingGroup.isSimpleGroup (show 5 ≤ Nat.card (Fin j) by rw [Nat.card_fin]; omega)
  let : IsSimpleGroup c.denote := f.isSimpleGroup
  exact ⟨j,hj,GI.Simple.alt_degree_le (by omega) f (embeds c),⟨f⟩⟩

def base : Domain c.group (Fin m) :=
  ⟨c.action,c.action_faithful,List.finRange m,List.mem_finRange,List.nodup_finRange _⟩

variable (h : large c.denote)

def model : Presentation m m c.group c.denote where
  domain := base c
  project := c.project
  onto := c.project_surjective
  gens := (base c).reduce c.generators
  generated := ((base c).reduce_eq _).trans c.generated
  short := by simpa only [Fintype.card_fin] using (base c).reduce_bound c.generators
  low := (base c).reduce c.relations
  kernel := ((base c).reduce_eq _).trans (c.denominator_generated.trans c.ker_project.symm)
  short_low := by simpa only [Fintype.card_fin] using (base c).reduce_bound c.relations
  order := Nat.card c.denote
  exact_order := rfl
  model := size c h

def chart : Letters.Frame where
  s := m
  d := m
  A := c.group
  T := c.denote
  p := model c h
  hit := (model c h).search.hit

theorem act_eq : (chart c h).act = c.group.subtype := by
  change c.action.toPerm = _
  rw [Cover.action, RightAction.toPerm_ofPerm]

abbrev degree := (chart c h).z.points.length

abbrev coordinates : c.denote ≃* alternatingGroup (Fin (degree c h)) :=
  (chart c h).z.recognize

theorem nine : 9 ≤ degree c h := (chart c h).z.size.1

theorem small : degree c h ≤ m := (chart c h).z.size.2

end GI.LogSquared.Alphabet
end
