module

public import GIE.Pasting.Matrix
public import GIE.Lift.Run

@[expose] public section

/-! # Only the row names are renumbered by the successful comparison -/

noncomputable section
namespace GIE.Pasting

open GI Equiv GIE.Records GI.FiniteAlgebra.Transport

variable {G H : Type} [Group G] [Group H] {n m b t : ℕ}
open GIE.Actions GIE.Arrays

open GIE.Lift GIE.Occurrences

structure Constraints (n t : ℕ) where
  b : ℕ
  fits : b ≤ t
  P : Fin n → Frame n b
  Q : Fin n → Frame n b
  allowed : Fin n → Fin n → Candidate.Result b
  law : GI.Rectangle (fun i j => answers (allowed i j))

def Constraints.accepts (c : Constraints n t) (g : Maps n) (i j : Fin n) :=
  ∃ r ∈ answers (c.allowed i j), Align (c.P i) (c.Q j) g r

def Can (q : Stage) (c : Constraints q.n q.t) (g : Maps q.n) :=
  g ∈ Candidate.members q.old ∧ ∃ u : Maps q.n,
    ∀ j, q.F (u j) = Lift.act q.k g (q.G j) ∧ c.accepts g (u j) j

def Must (q : Stage) (c : Constraints q.n q.t) (g : Maps q.n) :=
  g ∈ Candidate.members q.old ∧ Same q.F q.G (Lift.act q.k g) ∧
    ∀ i j, q.F i = Lift.act q.k g (q.G j) → c.accepts g i j

structure Link where
  a : Live
  c : Constraints a.b.n a.b.t

namespace Link

variable (x : Link)

def subject : Candidate x.a.b.n x.a.b.t := ⟨x.a.z,x.a.small⟩

def box : Box where
  n := x.a.b.n
  b := x.c.b
  m := x.a.b.n
  t := x.a.b.t
  fits := x.c.fits
  G := x.a.group.K
  D := x.subject.acting x.a.b.bound
  ρ := x.a.group.numbered
  P := x.c.P
  Q := fun j y i => x.c.Q (x.a.group.rep⁻¹ j) (x.a.z.rep⁻¹ y) i
  allowed := fun i j => x.c.allowed i (x.a.group.rep⁻¹ j)
  rectangle := fun _ _ _ _ _ _ _ a b d => x.c.law a b d

def lift (g : x.a.group.K) := x.a.group.numbered g * x.a.group.rep

theorem moved (g : x.a.group.K) (j : Fin x.a.b.n) :
    x.a.b.F (x.lift g j) = Lift.act x.a.b.k (g.val * x.a.z.rep) (x.a.b.G j) := by
  rw [lift,Perm.mul_apply,x.a.group.value,Family.rep,x.a.group.based.value,map_mul]
  rfl

theorem test (g : x.a.group.K) (i : Fin x.a.b.n) :
    x.box.permits i (x.box.row.act i g) g ↔
      x.c.accepts (g.val * x.a.z.rep) i ((x.lift g)⁻¹ i) := by
  change (∃ r ∈ answers (x.c.allowed i (x.a.group.rep⁻¹ ((x.a.group.numbered g)⁻¹ i))),
    ∀ y j, x.c.P i (g.val y) (r j) ↔
      x.c.Q (x.a.group.rep⁻¹ ((x.a.group.numbered g)⁻¹ i)) (x.a.z.rep⁻¹ y) j) ↔ _
  rw [Constraints.accepts,lift,mul_inv_rev,Perm.mul_apply]
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  constructor
  · intro h y j
    simpa using h (x.a.z.rep y) j
  · intro h y j
    simpa using h (x.a.z.rep⁻¹ y) j

theorem solution (g : x.a.group.K) :
    g ∈ x.box.solutions ↔ ∀ j, x.c.accepts (g.val * x.a.z.rep) (x.lift g j) j := by
  constructor
  · intro h j
    have e := (x.test g _).mp (h (x.lift g j))
    simpa using e
  · intro h i
    change Fin x.a.b.n at i
    have v := h ((x.lift g).symm i)
    erw [(x.lift g).apply_symm_apply i] at v
    exact (x.test g i).mpr v

variable {l : ℕ} (S : Backend.Tables l)

def solve := Fiber.image x.box.D.embedding x.a.z.rep (x.box.solve S)

end Link

end GIE.Pasting
