module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.Job
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Chart

@[expose] public section

/-!
# Coordinate tables in the original order

The affine target and the homogeneous displacements are read by the
same chart interpreter. For the linear part we apply the conjugation
on the original upper handles before reading their chart rows.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine

open Formula Image GI.Faithful GI.Faithful.Layer
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {d : α → ℕ}

structure Chart (Γ : Context α) (t : ∀ a, TopQuestion (d a)) (B U : ∀ a, Slice (t a).J)
    (i : ∀ a, Fin (t a).q) : Prop extends Slot Γ t i where
  prime : Num Γ (fun a => (B a).characteristic (U a))
  lower : Plan.Given Γ B
  upper : Plan.Given Γ U

namespace Chart

variable {Γ : Context α} {t : ∀ a, TopQuestion (d a)} {B U : ∀ a, Slice (t a).J}
    {i : ∀ a, Fin (t a).q} (h : Chart Γ t B U i)

include h

theorem lift (k : α → ℕ) :
    Chart (Γ.bindFin k) (fun z => t z.1) (fun z => B z.1) (fun z => U z.1)
      (fun z => i z.1) :=
  ⟨h.toSlot.lift k,h.prime.liftFin k,h.lower.liftFin k,h.upper.liftFin k⟩

variable [v : ∀ a, (B a).VectorLayer (U a)]

theorem count : Num Γ (fun a => ((B a).chart (U a)).tests.length) := by
  apply h.upper.count.congr
  intro a
  exact (List.length_map _).trans
    ((B a).coordinates_length (U a) ((B a).characteristic (U a))).2.symm

theorem read (x : ∀ a, (t a).J.cover.group)
    (hx : Scan.Table Γ (fun a => (t a).J.cover.group.subtype (x a)))
    (y : ∀ a, Additive ((B a).factor (U a)))
    (hy : ∀ a, (B a).cover.project (x a) = (y a).toMul.val) :
    Word Γ (fun a => row ((B a).chart (U a)) (y a)) :=
  Solvable.chart (J := fun a => (t a).J) (B := B) (U := U)
    h.degree h.prime h.lower h.upper x hx y hy

theorem basis :
    Word Γ (fun a => rows ((B a).chart (U a)) ((B a).chart (U a)).gens) := by
  let k := fun a => (U a).handles.length
  let x := fun z : Σ a, Fin (k a) => (U z.1).handles.get z.2
  let r := fun a => ((B a).suffix (U a) ((B a).characteristic (U a))).row
  have hx := Solvable.handle (J := fun z : Σ a, Fin (k a) => (t z.1).J)
    (U := fun z => U z.1) (h.degree.liftFin k) (h.upper.liftFin k) Sigma.snd (Num.finIndex Γ k)
  have hw := (h.lift k).read (fun z => (x z).val) hx (fun z => r z.1 (x z)) (fun _ => rfl)
  apply (collect Codec.nat.list (fun a => (U a).handles)
    (fun a y => values ((B a).chart (U a)) (r a y)) (Solvable.handle_count h.upper) hw).congr
  intro a
  change _ = Codec.nat.list.list.put (((U a).handles.map (r a)).map _)
  rw [List.map_map]
  rfl

variable {p : ∀ a, GeneratorCoset (Pair (t a))}
    (e : ∀ a, Site ((t a).quotient (B a)) ((B a).passage (U a) (v a).strict.le) (i a) (p a))

theorem goal (hr : Scan.Table Γ (fun a => Wreath.square (t a).faithful (p a).rep)) :
    Word Γ (fun a => row ((B a).chart (U a))
      ((e a).rhs ((B a).factor (U a)) ((B a).kernel (U a) (v a).strict.le))) :=
  h.read (fun a => target (t a) (i a) (p a).rep) (h.toSlot.target_table (fun a => (p a).rep) hr)
    _ (fun a => target_project (t a) (i a) (B a) (U a) (e a))

theorem offsets
    (hg : PermList Γ (fun a => (p a).generators.map (Wreath.square (t a).faithful))) :
    Word Γ (fun a => rows ((B a).chart (U a))
      ((members (t a) (p a)).map
        ((e a).lhs ((B a).factor (U a)) ((B a).kernel (U a) (v a).strict.le)))) := by
  let k := fun a => (members (t a) (p a)).length
  let x := fun z : Σ a, Fin (k a) => (members (t z.1) (p z.1)).get z.2
  let r := fun a => (e a).lhs ((B a).factor (U a)) ((B a).kernel (U a) (v a).strict.le)
  have hx := gen_tables (p := p) h.toSlot hg
  have hl := (h.lift k).toSlot.displacement_table (fun z => (x z).val) hx
  have hw := (h.lift k).read (fun z => displacement (t z.1) (i z.1) (x z).val) hl
    (fun z => r z.1 (x z))
    (fun z => displacement_project (t z.1) (i z.1) (B z.1) (U z.1) (e z.1) (x z))
  apply (collect Codec.nat.list (fun a => members (t a) (p a))
    (fun a y => values ((B a).chart (U a)) (r a y)) (gen_count (t := t) (p := p) hg) hw).congr
  intro a
  rw [rows,List.map_map]
  rfl

end Chart
end GI.RAM.First.Quartic.Inflation.Affine
