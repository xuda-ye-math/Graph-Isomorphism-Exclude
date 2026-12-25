module

public import GIMachine.Quartic.Affine.Digit.Line
public import GIMachine.Quartic.Affine.Descent.View
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Frame
public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Adjust

@[expose] public section

/-!
# Viewing the scalar correction on its original permutation base
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Scalar

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate GI.FiniteAlgebra.Transport Digit

structure Line where
  d : ℕ
  p : ℕ
  [prime : Fact p.Prime]
  P : Type
  [fin : Fintype P]
  [eq : DecidableEq P]
  M : GI.Vector.Affine.Frame.{0,0,0} p P d
  m : ℕ
  u : M.G →* Perm m
  v : Descent.View M u
  x : Job M
  y : M.VectorPair
  b : GeneratorCoset M.G
  hs : M.action.Simple
  valid : Valid y b

attribute [instance] Line.prime Line.fin Line.eq

namespace Line

variable (s : Line)

abbrev G := listGroup s.b.generators
abbrev act := s.u.comp s.G.subtype

def frame : Solvable.Frame where
  p := s.p
  P := s.P
  N := s.valid.frame s.hs
  n := s.m
  e := s.v.e
  order := s.v.points

theorem act_eq : s.frame.act = s.act :=
  congrArg (fun f : s.M.G →* Perm s.m => f.comp s.G.subtype) s.v.numbered

theorem generators_eq : s.frame.N.gens.map s.act = s.b.generators.map s.u := by
  change (asMembers _ _ rfl).map (fun g => s.u g.val) = _
  rw [asMembers,List.map_map]
  exact List.attach_map_val

theorem image_eq (g : s.G) : s.frame.rows (s.frame.images g) =
    Elimination.rows s.M.coords.tests
      ((s.M.lineRows s.y.source).map (s.M.action.act g.val)) := by
  change Elimination.rows (s.M.lineData s.y.source).tests
    ((s.M.lineData s.y.source).gens.map ((s.M.action.onLine s.M.opBasis s.y.source
      s.G (s.valid.on_line s.hs)).act g)) = _
  rw [line_rows,← line_gens]
  simp only [List.map_map]
  rfl

abbrev source : s.frame.N.V := s.valid.initial s.hs
abbrev goal : s.frame.N.V := s.valid.final s.hs
abbrev job : Solvable.Job := ⟨s.frame,s.valid.equation s.hs⟩

end Line

structure Visible {α : Type} (Γ : Context α) (s : α → Line) : Prop where
  data : Data Γ (M := fun i => (s i).M) (fun i => (s i).u) (fun i => (s i).x)
  source : Word Γ (fun i => Elimination.row (s i).M.coords.tests (s i).y.source)
  target : Word Γ (fun i => Elimination.row (s i).M.coords.tests (s i).y.target)
  gens : PermList Γ (fun i => (s i).b.generators.map (s i).u)
  rep : Scan.Table Γ (fun i => (s i).u (s i).b.rep)

namespace Visible

variable {α : Type} {Γ : Context α} {s : α → Line}

theorem pull (h : Visible Γ s) {β : Type} {Δ : Context β} (e : β → α) (a : Γ.Key → Δ.Key)
    (he : ∀ k z, Δ.val (a k) z = Γ.val k (e z)) : Visible Δ (fun z => s (e z)) :=
  ⟨h.data.pull e a he,h.source.pull e a he,h.target.pull e a he,
    Word.pull h.gens e a he,Word.pull h.rep e a he⟩

theorem liftFin (h : Visible Γ s) (k : α → ℕ) : Visible (Γ.bindFin k) (fun z => s z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

end Visible
end GI.RAM.First.Quartic.Inflation.Affine.Scalar
