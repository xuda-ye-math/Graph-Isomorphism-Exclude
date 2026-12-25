module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.AlphabetSize

@[expose] public section

/-!
# A simple target and its computed alphabet

Only the ordered generators, their action degree and the common
listing cap are used in the formulas. The recognition result and
the exact group order are computed from these data.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Rows GI.Height.Compute GI.Tables.Fixed.Recognition
open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.Large.Linear.Engine.Order (binary_order)

structure Catalogue where
  v : Atom.View
  [finite : Finite v.G]
  [simple : IsSimpleGroup v.G]
  [perfect : Group.IsPerfect v.G]
  s : List v.G
  hs : listGroup s = ⊤
  cap : ℕ
  bound : Nat.card v.G ≤ cap

attribute [instance] Catalogue.finite Catalogue.simple Catalogue.perfect

namespace Catalogue

variable (x : Catalogue)

abbrev alpha := Alphabet.compute x.s x.hs x.v.D
abbrev detect := Detect.recognize x.v.D x.s x.hs
abbrev degree := x.detect.getD 0
abbrev order := x.v.D.order x.s

theorem small_iff : x.degree = 0 ↔ x.detect = none := by
  unfold degree
  cases h : x.detect with
  | none => simp
  | some k =>
    have hk := ((Detect.recognize_iff x.v.D x.s x.hs).mp h).1
    simp [show k ≠ 0 by omega]

theorem large (h : x.degree ≠ 0) : x.detect = some x.degree := by
  unfold degree at *
  cases e : x.detect with
  | none => rw [e] at h; exact (h rfl).elim
  | some k => rfl

theorem detected (h : x.degree ≠ 0) :
    9 ≤ x.degree ∧ Nonempty (x.v.G ≃* GI.Tables.Label.Decode.Alt x.degree) :=
  (Detect.recognize_iff x.v.D x.s x.hs).mp (x.large h)

variable {α β : Type} {Γ : Formula.Context α} {x : α → Catalogue}

structure Data (Γ : Formula.Context α) (x : α → Catalogue) : Prop where
  length : Num Γ (fun i => (x i).v.n)
  gens : Shown Γ (fun i => (x i).v) (fun i => (x i).s)
  cap : Num Γ (fun i => (x i).cap)

namespace Data

variable (h : Data Γ x)
include h

theorem reindex (e : β → α) : Data (Γ.reindex e) (fun i => x (e i)) :=
  ⟨h.length.reindex e,h.gens.reindex e,h.cap.reindex e⟩

theorem liftFin (m : α → ℕ) : Data (Γ.bindFin m) (fun z => x z.1) :=
  ⟨h.length.liftFin m,h.gens.liftFin m,h.cap.liftFin m⟩

theorem degree : Num Γ (fun i => (x i).degree) :=
  recognized binary_order (trials binary_order) profiles
    (fun i => (x i).v) (fun i => (x i).s) (fun i => (x i).hs) h.length h.gens

theorem order : Num Γ (fun i => (x i).order) :=
  Affine.Chart.Locate.order_num (fun i => (x i).v) (fun i => (x i).s)
    (fun i => (x i).cap) h.length h.gens h.cap (fun i => by
      rw [order_eq _ _ (x i).hs]
      exact (x i).bound)

theorem size : Num Γ (fun i => (x i).alpha.points.length) :=
  size_num (fun i => (x i).v) (fun i => (x i).s) (fun i => (x i).hs)
    (fun i => (x i).alpha) h.length h.gens h.cap (fun i => (x i).bound)

end Data
end Catalogue
end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
