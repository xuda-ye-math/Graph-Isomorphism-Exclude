module

public import GIE.Subsets.Run
public import GIMachine.First.Meet.Prices

@[expose] public section

/-! # Live and empty state equations, with a uniform cap on the state -/

noncomputable section
namespace GIE.Subsets

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Labels GI.RAM.First.Quartic.Inflation GI.FiniteAlgebra
open GIE.Columns GIE.Transport GIE.Vectors GIE.Machine

section
variable {G : Type} [Group G] {X Y : Set G} {b : ℕ}
    (a : Fiber X b) (h : Y ⊆ X)
    (f : ∀ z : GeneratorCoset G, z.solutions = X →
      Fiber {g : listGroup z.generators | g.val * z.rep ∈ Y} b)

theorem stuck (e : a.answer = none) : (a.refine h f).answer = none := by
  unfold Fiber.refine
  split
  · rfl
  · simp_all

theorem continue_some {z : GeneratorCoset G} (e : a.answer = some z) (hz : z.solutions = X) :
    (a.refine h f).answer =
      (f z hz).answer.map (Fiber.place (listGroup z.generators).subtype z.rep) := by
  unfold Fiber.refine
  split
  · simp_all
  · rename_i q hq
    have eq := Option.some.inj (hq.symm.trans e)
    subst q
    rfl

end

theorem cap {G : Type} [Group G] {X : Set G} {v : ℕ}
    (u : G →* Equiv.Perm (Fin v)) (a : Fiber X (v*v)) :
    (Solvable.reply u a.answer).length ≤ (v+2)^5 :=
  Meet.tag_length _ (Meet.projected_compact u a.answer (fun z h => by
    rw [pow_two]
    exact a.short z h))

namespace Request

variable (S : CoprimeSolver) (q : Request)

def atLevel (j : ℕ) (h : j ≤ q.u) := series S q.D q.ρ q.A.family q.B.family q.ok j h

def state (j : ℕ) := if h : j ≤ q.u then
    Solvable.reply q.D.embedding (q.atLevel S j h).answer else []

theorem state_eq (j : ℕ) (h : j ≤ q.u) :
    q.state S j = Solvable.reply q.D.embedding (q.atLevel S j h).answer :=
  dite_eq_left h

theorem bounded (j : ℕ) (h : j < q.u) : (q.state S j).length ≤ (q.v+2)^5 := by
  rw [state_eq S q j h.le]
  exact cap _ _

end Request

abbrev Index := Positions Request.u

namespace Index
variable (S : CoprimeSolver) (y : Index)

def arg := stage y.1.input y.2.val (y.1.state S y.2.val)
def result := y.1.state S (y.2.val+1)
def fiber := y.1.atLevel S y.2.val y.2.isLt.le
def dead := (fiber S y).answer = none

theorem stop (h : dead S y) : result S y = [false] := by
  rw [result,Request.state_eq _ _ _ y.2.isLt]
  unfold Request.atLevel
  erw [series,stuck _ _ _ h]
  rfl

variable {S y}
def display (z : GeneratorCoset y.1.G) (hz : (fiber S y).answer = some z) : Live :=
  ⟨y.1,y.2,z,by have e := (fiber S y).exact; rw [hz] at e; exact e⟩

theorem step {z : GeneratorCoset y.1.G} (hz : (fiber S y).answer = some z) :
    arg S y = (display z hz).input ∧ result S y = (display z hz).update S := by
  constructor
  · rw [arg,Request.state_eq _ _ _ y.2.isLt.le]
    change stage _ _ (Solvable.reply _ (fiber S y).answer) = _
    rw [hz]
    rfl
  · rw [result,Request.state_eq _ _ _ y.2.isLt]
    unfold Request.atLevel
    erw [series,continue_some _ _ _ hz (display z hz).eq]
    rfl

end Index

end GIE.Subsets
