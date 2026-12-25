module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Additive.Domain
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Additive.Pull
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Rows
public import GIMachine.Quartic.Field.Wire

@[expose] public section

/-!
# The additive terminal call from the displacement matrix

The input contains one row per generator and a final row for the
target. The tests need only separate vectors. No independence or
choice of quotient sections is used.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Additive

open Formula Image Atom GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    (c : ∀ a, Coordinates (ZMod (p a)) (V a))

theorem probe_table (y : ∀ a, V a) (hp : Num Γ p)
    (hy : Word Γ (fun a => Affine.row (c a) (y a))) :
    Scan.Table Γ (fun a => (view (c a).tests.length (p a)).act (probe (c a) (y a))) := by
  let e := fun a => (c a).tests.length
  let f := fun a (u : V a →ₗ[ZMod (p a)] ZMod (p a)) => u (y a)
  have hw : Word Γ (fun a => Coeff.vector (c a).tests (f a)) := hy
  apply table (e := e) (p := p) (fun a => probe (c a) (y a)) (Coeff.width hw) hp
  exact (Coeff.get (hw.liftFin e) (j := Sigma.snd) (Num.finIndex Γ e)).num

variable (v : α → View) (s : ∀ a, List (v a).G) (f : ∀ a, (v a).G → V a)
    (hp : Num Γ p) (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hf : Word Γ (fun a => Affine.rows (c a) ((s a).map (f a))))

include hf in
theorem offsets :
    Word Γ (fun a => Coeff.matrix (s a) (c a).tests
      (fun g u => u (f a g))) := by
  apply hf.congr
  intro a
  rw [Affine.rows, Coeff.matrix, List.map_map]
  rfl

include hp hn hs hf

set_option maxHeartbeats 600000 in
theorem fiber (y : ∀ a, V a) (hy : Word Γ (fun a => Affine.row (c a) (y a))) :
    Word Γ (fun a => reply (v a).act (additiveFiber (c a) (v a).D.ρ
      (v a).D.points (s a) (f a) (y a))) := by
  let e := fun a => (c a).tests.length
  let w := fun a => view (e a) (p a)
  let l := fun a => (s a).length
  have hc : Num Γ e := (Restrict.count_num hy).congr (fun _ => List.length_map _)
  have ht := offsets c v s f hf
  have hz : Word (Γ.bindFin l) (fun z => Affine.row (c z.1)
      (f z.1 ((s z.1).get z.2))) :=
    Coeff.row (hc.liftFin l) (ht.liftFin l) (i := Sigma.snd) (Num.finIndex Γ l)
  have hx := probe_table (Γ := Γ.bindFin l) (p := fun z => p z.1) (V := fun z => V z.1)
    (fun z => c z.1) (fun z => f z.1 ((s z.1).get z.2)) (hp.liftFin l) hz
  have hg := Probe.mapTables (l := s) (n := fun a => e a * p a)
    (fun a g => (w a).act (probe (c a) (f a g))) (Coeff.rows ht) hx
  exact pull v w s (fun a g => probe (c a) (f a g)) hn (hc.mul hp) hs hg
    (fun a => probe (c a) (y a)) (probe_table c y hp hy)

end GI.RAM.First.Quartic.Inflation.Solvable.Additive
