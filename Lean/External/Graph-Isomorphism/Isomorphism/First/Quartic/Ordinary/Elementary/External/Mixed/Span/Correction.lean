module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Span.Tests

@[expose] public section

/-!
# Reading the correction and its certificate of success
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Span

open Formula Image GI.Position.Equalizer GI.RAM.Quartic
open GI.Faithful GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra (Coordinates)


open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.Position.Batches GI.RAM.Quartic.Elimination

open MulOpposite

section

variable (y : Prime.Job)

abbrev value (u : y.N.Cˣ) := op u.val
abbrev adjust (rs ts : List y.N.V) (g : y.N.A.ambient) :=
  y.N.D.correction y.B.e y.N.a y.b rs ts g

theorem unwrap (rs ts : List y.N.V) (g : y.N.A.ambient) :
    (adjust y rs ts g).map (value y) = y.N.D.rawCorrection y.B.e y.N.a y.b rs ts g := by
  unfold adjust GI.Position.Batches.Context.correction
  have eq : ∀ (o : Option y.N.Cᵐᵒᵖ) (h : ∀ u ∈ o, IsUnit u),
      (o.pmap (p := IsUnit) (fun u hu => FiniteAlgebra.withInverse y.N.a u.unop hu.unop) h).map
        (value y) = o := by
    rintro (_|u) _ <;> rfl
  exact eq _ _

abbrev code (s : Option y.N.Cˣ) := Elimination.result (coordinates y).tests (s.map (value y))

end

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Prime.Job}

theorem correction (h : Prime.Seen Γ x) (op : UnitRAM.Serves)
    (hf : ∀ i, Faithful (x i)) (rs ts : ∀ i, List (x i).N.V)
    (hr : Word Γ (fun i => (x i).rows (rs i))) (ht : Word Γ (fun i => (x i).rows (ts i)))
    (g : ∀ i, (x i).N.A.ambient) (hg : Scan.Table Γ (fun i => (x i).amb (g i))) :
    Word Γ (fun i => code (x i) (adjust (x i) (rs i) (ts i) (g i))) :=
  (raw h op hf rs ts hr ht g hg).congr fun i =>
    congrArg (Elimination.result (coordinates (x i)).tests) (unwrap _ _ _ _).symm

variable {s : ∀ i, Option (x i).N.Cˣ} (w : Word Γ (fun i => code (x i) (s i)))
include w

theorem present : Num Γ (fun i => bit ((s i).isSome = true)) := by
  apply (w.iteTop (Word.bit _ true) (Word.const _ [])).length.congr
  intro i
  cases s i <;> simp [bit] <;> rfl

theorem strip (u : ∀ i, (x i).N.Cˣ) (e : ∀ i, s i = some (u i)) :
    Word Γ (fun i => scalar (x i) (value (x i) (u i))) :=
  (w.drop (Num.const _ 1)).congr fun i => by rw [e i]; rfl

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Span

