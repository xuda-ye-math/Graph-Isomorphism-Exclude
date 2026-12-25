module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankDisplayed

@[expose] public section

/-! # Specialize the comparison reader to the two ordered stack frames -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

section
variable {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r}
    {u : Stored d} {w : ProductWork u} (s : Setup w) (l : Reached d) (g : l.Batch)

def atTask (h : (s.task l g).same) : Query where
  a := a
  prime := s.prime
  r := r
  layout := d.layout
  F := u.F
  V := u.V
  finite := s.finite
  algebra := s.algebra
  model := u.model
  n := s.n
  e := s.e
  b := s.basis
  c := s.field
  k := (s.task l g).left.1
  le := Stack.rank_le (s.task l g).left.2 s.basis
  left := (s.task l g).first
  right := (s.task l g).second h
  left_injective := Stack.frame_injective _
  right_injective := Stack.frame_injective _
  main := s.main
  covers := s.covers
  polar := s.polar

theorem exact_output (h : (s.task l g).same) :
    (atTask s l g h).output = Solvable.reply (s.task l g).act ((s.task l g).call h).answer := rfl

end

variable {x : α → PointBoard} {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {u : ∀ i, Stored (d i)}
    {w : ∀ i, ProductWork (u i)} (s : ∀ i, Setup (w i))


theorem compareAt (h : LightBoard Γ x) (m : LocalCharts Γ x) (z : PointBoard.Sizes Γ x)
    (rad : Num Γ r) (room : JobTape.Room Γ r)
    (f : Arithmetic s Γ) (act : Acts s Γ)
    (l : ∀ i, Reached (d i)) (g : ∀ i, (l i).Batch)
    (p : Query.Positive) : CompareAt s l g Γ := by
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Module (ZMod (x i).p) (u i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (u i).F)
  unfold Arithmetic at f
  unfold CompareAt
  intro _ _ _ _ β Δ e inc eq k L R
  let q := fun i => atTask (s (e i)) (l (e i)) (g (e i)) (eq i)
  apply Word.congr (f := fun i => (q i).output) _ (fun i => exact_output _ _ _ (eq i))
  apply Query.resolve (q := q) _ p
  refine ⟨h.pull inc,m.pull inc,z.pull inc,rad.weaken inc,room.pull inc,
    f.2.weaken inc,f.1.weaken inc,k,L,R,?_⟩
  intro γ Ξ t b a ha
  exact act (e := e ∘ t) ⟨b.port ∘ inc.port,fun j i =>
    (b.value (inc.port j) i).trans (inc.value j (t i))⟩
    (fun i => assignment (x (e (t i))).D (a i)) ha

end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
