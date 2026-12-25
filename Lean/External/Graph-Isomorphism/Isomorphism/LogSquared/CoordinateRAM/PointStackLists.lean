module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackTask

@[expose] public section

/-! # Compute both basis lengths and both cyclic input matrices -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
namespace StackRead
variable {t : α → Task} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    [∀ i, Module (ZMod (p i)) (t i).V]
    {a : ∀ i, Coordinates (ZMod (p i)) (t i).V}

structure Lists (Γ : Formula.Context α) (t : α → Task)
    {p : α → ℕ} [∀ i, Fact (p i).Prime] [∀ i, Module (ZMod (p i)) (t i).V]
    (a : ∀ i, Coordinates (ZMod (p i)) (t i).V) : Prop where
  left : Word Γ (fun i => Elimination.rows (a i).tests (values (t i).left))
  right : Word Γ (fun i => Elimination.rows (a i).tests (values (t i).right))

theorem Lists.ranks (h : Lists Γ t a) :
    Num Γ (fun i => (t i).left.1) ∧ Num Γ (fun i => (t i).right.1) := by
  constructor
  · exact (Elimination.count h.left).congr fun _ => by simp [values]
  · exact (Elimination.count h.right).congr fun _ => by simp [values]

theorem Lists.frames (h : Lists Γ t a) (e : ∀ i, (t i).same) :
    Word Γ (fun i => Elimination.rows (a i).tests (columns (t i).first)) ∧
    Word Γ (fun i => Elimination.rows (a i).tests (columns ((t i).second (e i)))) :=
  ⟨h.left.congr fun i => congrArg (Elimination.rows (a i).tests)
      (frame_columns (t i).left).symm,
    h.right.congr fun i => congrArg (Elimination.rows (a i).tests)
      (align_columns (t i).left (t i).right (e i)).symm⟩

variable {k : α → ℕ} [∀ i, Algebra (ZMod (p i)) (t i).K]
    [∀ i, IsScalarTower (ZMod (p i)) (t i).K (t i).V]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (t i).K}

theorem lists (h : ScalarChart Γ b a (fun i => (t i).a))
    (x : Word Γ (fun i => Elimination.rows (a i).tests (t i).xs))
    (y : Word Γ (fun i => Elimination.rows (a i).tests (t i).ys)) : Lists Γ t a :=
  ⟨(TowerReduction.canonical h x).congr fun i =>
      congrArg (Elimination.rows (a i).tests) (explicit_values (t i).a _ (t i).source).symm,
    (TowerReduction.canonical h y).congr fun i =>
      congrArg (Elimination.rows (a i).tests) (explicit_values (t i).a _ (t i).target).symm⟩

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
