module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Seed
public import Isomorphism.SingleExponential.Auxiliary.Refinement.Execute

@[expose] public section

/-!
# From a displayed initial comparison to one layer report
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite
open GI.Auxiliary.SingleExponential.Model GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Refinement

open Reduction HistoryRAM

section

variable {w : Site} {P : Prop} (t : w.Prepared) (r : t.Ready)
    (s : Seed t.equation r w.x.K) (keeps : w.goal ⊆ s.T) (ok : s.T = Set.univ → P)

def arena : Arena t r P where
  O := s.O
  alg := s.alg
  dec := Classical.typeDecidableEq _
  W := s.W
  scalar := s.scalar
  B := s.ground
  T := s.T
  Z := s.Z
  keeps := keeps
  complete := ok
  strict := s.size.trans_lt t.strict
  room := s.room.trans (Nat.pow_le_pow_left t.strict.le _)
  width := s.width.trans_lt t.strict
  cut := s.cut

def evaluateSeed {c : ℕ} (d : Displayed w.x) (S : SmallTable.Solver) (hc : 2 ≤ c)
    (E : Engine c) :=
  (t.arena r s keeps ok).solve s.current d S hc E

end

variable {α β : Type} {Γ : Context α} {Δ : Context β} {c : ℕ}
    {f : Components.entries.Steps c} {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready}
    {P : α → Prop} (h : AtRecord f Γ w d t r)
    (s : ∀ i, Seed (t i).equation (r i) (w i).x.K)
    (keeps : ∀ i, (w i).goal ⊆ (s i).T)
    (ok : ∀ i, (s i).T = Set.univ → P i)
    (view : Seed.Display Γ (fun i => (w i).x.localList) s)
include h view

theorem AtRecord.fromSeed :
    AtArena f Γ w d t r (fun i => (t i).arena (r i) (s i) (keeps i) (ok i)) :=
  ⟨h,view.base,view.expose⟩

omit h in
theorem loadedSeed :
    Loaded Γ w (a := fun i => (t i).arena (r i) (s i) (keeps i) (ok i))
      (fun i => (s i).current) := view.data

theorem AtRecord.evaluateSeed (S : SmallTable.Solver) (hc : 2 ≤ c)
    {E : Engine c} (hE : E.Renders) :
    Report f Γ w t r (fun i => (t i).evaluateSeed (r i) (s i) (keeps i) (ok i) (d i) S hc E) :=
  @AtArena.solve α Γ c f w d t r P (fun i => (t i).arena (r i) (s i) (keeps i) (ok i))
    (fun i => (s i).current) (h.fromSeed s keeps ok view)
    (loadedSeed s keeps ok view) S hc E hE

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
