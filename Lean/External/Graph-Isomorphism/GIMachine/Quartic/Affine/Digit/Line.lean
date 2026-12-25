module

public import GIMachine.Quartic.Affine.Nonunit.Commutant
public import GIReduce.Vector.Affine.Principal.Rows

@[expose] public section

/-!
# Visible coordinates on the selected scalar line

Evaluate the chosen commutant basis on the selected row. Its images
are the exact spanning rows of the line. The tests on the line are
the ambient coordinate tests restricted to those rows.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra

section Equations

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (M : GI.Vector.Affine.Frame.{0,0,0} p P d) (v : M.V)

theorem line_width : (M.lineData v).tests.length = M.coords.tests.length := List.length_map _

theorem line_values (y : M.action.line M.opBasis v) :
    Elimination.values (M.lineData v).tests y = Elimination.values M.coords.tests y.val := by
  simp only [Elimination.values, Frame.lineData, List.map_map]
  rfl

theorem line_row (y : M.action.line M.opBasis v) :
    Elimination.row (M.lineData v).tests y = Elimination.row M.coords.tests y.val :=
  congrArg Codec.nat.list.put (line_values _ _ y)

theorem line_rows (ys : List (M.action.line M.opBasis v)) :
    Elimination.rows (M.lineData v).tests ys =
      Elimination.rows M.coords.tests (ys.map (M.action.line M.opBasis v).subtype) := by
  rw [Elimination.rows,Elimination.rows,List.map_map]
  exact congrArg Codec.nat.list.list.put
    (List.map_congr_left fun y _ => line_values M v y)

theorem line_gens : (M.lineData v).gens.map (M.action.line M.opBasis v).subtype = M.lineRows v :=
  Coordinates.innerRows_map _ _ (M.lineRows_spec v).le

theorem line_basis : Elimination.rows (M.lineData v).tests (M.lineData v).gens =
    Elimination.rows M.coords.tests (M.lineRows v) := by
  rw [line_rows,line_gens]

end Equations

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x) (v : ∀ a, (M a).V)
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a)))

include h hv

set_option maxHeartbeats 600000 in
theorem lineRows :
    Word Γ (fun a => Elimination.rows (M a).coords.tests ((M a).lineRows (v a))) := by
  let xs := fun a => (M a).comData.gens
  let n := fun a => (xs a).length
  let T := fun z : Σ a, Fin (n a) => (xs z.1).get z.2
  have hb := h.commutantBasis.basis
  have ht := Elimination.all_rows (p := p) (V := fun a => (M a).action.commutant (M a).opBasis)
    (xs := xs) (cs := fun a => (M a).comData.tests) h.commutantBasis.width hb
  have he := (h.liftFin n).commutantEnd T ht
  have hy := (h.liftFin n).endEval (fun z => (T z).val) (fun z => v z.1) he (hv.liftFin n)
  exact Elimination.map_rows (p := p) (V := fun a => (M a).V)
    (I := fun a => (M a).action.commutant (M a).opBasis) (l := xs)
    (cs := fun a => (M a).coords.tests)
    (fun a => GI.FiniteAlgebra.Solvable.evaluate ((M a).action.commutant (M a).opBasis) (v a))
    h.commutantBasis.height hy

theorem lineBasis :
    Word Γ (fun a => Elimination.rows ((M a).lineData (v a)).tests
      ((M a).lineData (v a)).gens) :=
  (lineRows h v hv).congr fun a => (line_basis (M a) (v a)).symm

end GI.RAM.First.Quartic.Inflation.Affine.Digit
