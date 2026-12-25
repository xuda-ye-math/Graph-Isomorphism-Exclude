module

public import GIReduce.Vector.Affine.SingleExponential.Service
public import GIMachine.Quartic.Affine.Seed.Comparison
public import GIMachine.Quartic.Affine.Change.Outside
public import GIMachine.Quartic.Elimination.Fixed

@[expose] public section

/-!
# Displayed coordinates of the affine component

The common fixed space is computed by simultaneous linear equations.
Reducing ambient rows modulo this space produces all quotient probes,
both for points and for the linear part of the local action.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Quartic

section

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {x : Job M} (w : x.Seed)

abbrev localSpace := w.system.Component (Origin w)
abbrev localChart := w.localCoords (Origin w)
abbrev project := (w.system.window (Origin w)).mkQ

theorem project_values (xs : List M.V) :
    Elimination.rows (localChart w).tests (xs.map (project w)) =
    Elimination.rows (M.coords.outside (w.rows (Origin w))).tests
      (xs.map (rowSpan (ZMod p) (w.rows (Origin w))).mkQ) := by
  have eq (U : Submodule (ZMod p) M.V) (e : rowSpan (ZMod p) (w.rows (Origin w)) = U) :
      let c : Coordinates (ZMod p) (M.V ⧸ U) := e ▸ M.coords.outside (w.rows (Origin w))
      Elimination.rows c.tests (xs.map U.mkQ) =
        Elimination.rows (M.coords.outside (w.rows (Origin w))).tests
          (xs.map (rowSpan (ZMod p) (w.rows (Origin w))).mkQ) := by
    subst U
    rfl
  exact eq _ (w.rows_span (Origin w))

theorem project_gens : (localChart w).gens = M.coords.gens.map (project w) := by
  have eq (U : Submodule (ZMod p) M.V) (e : rowSpan (ZMod p) (w.rows (Origin w)) = U) :
      let c : Coordinates (ZMod p) (M.V ⧸ U) := e ▸ M.coords.outside (w.rows (Origin w))
      c.gens = M.coords.gens.map U.mkQ := by
    subst U
    rfl
  exact eq _ (w.rows_span (Origin w))

theorem project_value (v : M.V) :
    Elimination.row (localChart w).tests (project w v) =
    Elimination.row (M.coords.outside (w.rows (Origin w))).tests
      ((rowSpan (ZMod p) (w.rows (Origin w))).mkQ v) := by
  have eq (U : Submodule (ZMod p) M.V) (e : rowSpan (ZMod p) (w.rows (Origin w)) = U) :
      let c : Coordinates (ZMod p) (M.V ⧸ U) := e ▸ M.coords.outside (w.rows (Origin w))
      Elimination.row c.tests (U.mkQ v) =
        Elimination.row (M.coords.outside (w.rows (Origin w))).tests
          ((rowSpan (ZMod p) (w.rows (Origin w))).mkQ v) := by
    subst U
    rfl
  exact eq _ (w.rows_span (Origin w))

end

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) (hx : Data Γ u x)

include h hx

theorem fixedSpace :
    Word Γ (fun a => Elimination.rows (M a).coords.tests ((w a).rows (Origin (w a)))) := by
  let s := fun a => (w a).factorGens (Origin (w a))
  let k := fun a => (s a).length
  have hg := Atom.Probe.entries (l := s) (f := fun a => u a) h.factorGens h.degree
  have hf := (hx.liftFin k).evaluate (fun z => (h.view z.1).some.faithful)
    (fun z => (s z.1).get z.2) hg
  have A : Elimination.Actions Γ (fun i => (M i).action) (fun i => (M i).coords) s :=
    ⟨hx.prime,hx.width,hx.basis,Atom.Probe.count (l := s) (f := fun a => u a) h.factorGens,hf.1⟩
  exact A.fixed (fun _ => []) (Elimination.empty (fun i => (M i).coords.tests))

omit h in
theorem chartWidth (w : ∀ a, (x a).Seed) :
    Num Γ (fun a => (localChart (w a)).tests.length) :=
  hx.width.congr fun a => ((w a).local_lengths (Origin (w a))).2.symm

theorem projectMany (xs : ∀ a, List (M a).V)
    (hv : Word Γ (fun a => Elimination.rows (M a).coords.tests (xs a))) :
    Word Γ (fun a => Elimination.rows (localChart (w a)).tests ((xs a).map (project (w a)))) :=
  (Change.project_many (fun a => (M a).coords) (fun a => (w a).rows (Origin (w a)))
    xs hx.prime hx.width (h.fixedSpace hx) hv).congr fun a => (project_values (w a) (xs a)).symm

theorem projectOne (v : ∀ a, (M a).V)
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a))) :
    Word Γ (fun a => Elimination.row (localChart (w a)).tests (project (w a) (v a))) :=
  (Change.project_one (fun a => (M a).coords) (fun a => (w a).rows (Origin (w a)))
    v hx.prime hx.width (h.fixedSpace hx) hv).congr fun a => (project_value (w a) (v a)).symm

theorem chartGens :
    Word Γ (fun a => Elimination.rows (localChart (w a)).tests (localChart (w a)).gens) := by
  apply (h.projectMany hx (fun a => (M a).coords.gens) hx.basis).congr
  intro a
  rw [project_gens]

theorem chartImages (g : ∀ a, Loop (w a)) (hg : Scan.Table Γ (fun a => u a (g a).val)) :
    Word Γ (fun a => Elimination.rows (localChart (w a)).tests ((localChart (w a)).gens.map
      (((w a).system.localLinear (Origin (w a))).act (g a)))) := by
  have hv := hx.evaluate (fun a => (h.view a).some.faithful) (fun a => (g a).val) hg
  apply (h.projectMany hx (fun a => images (M a) (g a).val) hv.1).congr
  intro a
  simp only [project_gens,images,List.map_map]
  rfl

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
