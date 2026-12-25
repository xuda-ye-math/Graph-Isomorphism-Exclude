module

public import GIReduce.Bound.Inflation.Job
public import GIMachine.First.Quartic.Projection.Cyclic.Matches
public import GIMachine.First.Quartic.Projection.Listed.Anchor.Matches

@[expose] public section

/-!
# Reading affine equations from a paired wreath permutation

All three operations use the ambient cover, before passing to the
elementary section.  This also works for a redundant generating list.
The representative has the opposite quotient order to a homogeneous
generator.  The action on a row is right conjugation by the left entry.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine

open Formula GI.Faithful GI.Faithful.Layer GI.RAM.QuarticProjection
open scoped IsMulCommutative GI.Faithful.Layer.Slice

section Algebra

variable {d : ℕ} (t : TopQuestion d) (i : Fin t.q)

abbrev Pair := t.Source × t.Source

def displacement (g : Pair t) : t.J.cover.group :=
  (g.1.base i)⁻¹ * g.2.base i

def target (g : Pair t) : t.J.cover.group :=
  g.1.base i * (g.2.base i)⁻¹

def moved (g : Pair t) (x : t.J.cover.group) : t.J.cover.group :=
  (g.1.base i)⁻¹ * x * g.1.base i

variable (B U : Slice t.J) [v : B.VectorLayer U] {p : GeneratorCoset (Pair t)}
    (e : Site (t.quotient B) (B.passage U v.strict.le) i p)

theorem target_project :
    B.cover.project (target t i p.rep) =
      (e.rhs (B.factor U) (B.kernel U v.strict.le)).toMul.val := by
  rw [target,map_mul,map_inv]
  rfl

theorem displacement_project (g : listGroup p.generators) :
    B.cover.project (displacement t i g.val) =
      (e.lhs (B.factor U) (B.kernel U v.strict.le) g).toMul.val := by
  rw [displacement,map_mul,map_inv]
  rfl

theorem moved_project (g : listGroup p.generators) (x : t.J.cover.group)
    (y : Additive (B.factor U)) (hx : B.cover.project x = y.toMul.val) :
    let := ChiefStep.section_normal (B := B.group) (U := U.group)
    B.cover.project (moved t i g.val x) =
      ((conjugate (B.factor U) e.left (B.characteristic U)).act g y).toMul.val := by
  let := ChiefStep.section_normal (B := B.group) (U := U.group)
  change _ = (MulAut.conjNormal (e.left g)⁻¹ y.toMul).val
  rw [moved,map_mul,map_mul,map_inv,hx,MulAut.conjNormal_apply,inv_inv]
  rfl

end Algebra

variable {α : Type} {Γ : Context α} {d : α → ℕ} {t : ∀ a, TopQuestion (d a)}
    {i : ∀ a, Fin (t a).q}

structure Slot (Γ : Context α) {d : α → ℕ} (t : ∀ a, TopQuestion (d a))
    (i : ∀ a, Fin (t a).q) : Prop where
  degree : Num Γ (fun a => (t a).J.degree)
  blocks : Num Γ (fun a => (t a).q)
  index : Num Γ (fun a => (i a).val)

namespace Slot

variable (h : Slot Γ t i)

theorem lift (k : α → ℕ) (h : Slot Γ t i) :
    Slot (Γ.bindFin k) (fun z => t z.1) (fun z => i z.1) :=
  ⟨h.degree.liftFin k,h.blocks.liftFin k,h.index.liftFin k⟩

include h

theorem points : Num Γ (fun a => (t a).points) :=
  h.blocks.add (h.blocks.mul h.degree)

variable (g : ∀ a, Pair (t a))
    (hg : Scan.Table Γ (fun a => Wreath.square (t a).faithful (g a)))

include hg

theorem entries :
    Scan.Table Γ (fun a => (t a).J.cover.group.subtype ((g a).1.base (i a))) ∧
    Scan.Table Γ (fun a => (t a).J.cover.group.subtype ((g a).2.base (i a))) := by
  obtain ⟨hl,hr⟩ := Cyclic.blocks (u := fun a => (t a).faithful) g h.points hg
  let R := fun a => Listed.Anchor.localNumber (t a).J
  exact ⟨Listed.Anchor.local_table R (fun a => (g a).1) i h.blocks h.degree h.index hl,
    Listed.Anchor.local_table R (fun a => (g a).2) i h.blocks h.degree h.index hr⟩

theorem target_table :
    Scan.Table Γ (fun a => (t a).J.cover.group.subtype (target (t a) (i a) (g a))) := by
  obtain ⟨hl,hr⟩ := h.entries g hg
  exact hl.mul (hr.inv h.degree) h.degree

theorem displacement_table :
    Scan.Table Γ (fun a => (t a).J.cover.group.subtype (displacement (t a) (i a) (g a))) := by
  obtain ⟨hl,hr⟩ := h.entries g hg
  exact (hl.inv h.degree).mul hr h.degree

theorem moved_table (x : ∀ a, (t a).J.cover.group)
    (hx : Scan.Table Γ (fun a => (t a).J.cover.group.subtype (x a))) :
    Scan.Table Γ (fun a => (t a).J.cover.group.subtype (moved (t a) (i a) (g a) (x a))) := by
  have hl := (h.entries g hg).1
  exact ((hl.inv h.degree).mul hx h.degree).mul hl h.degree

end Slot
end GI.RAM.First.Quartic.Inflation.Affine
