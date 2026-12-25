module

public import GIE.Pasting.Incidence
public import GIE.Actions.Projection
public import GIE.Backend.Strings

@[expose] public section

/-! # A table entry as the projection of one ordinary string comparison -/

noncomputable section
namespace GIE.Pasting

open GI Equiv GIE.Records GI.FiniteAlgebra.Transport

variable {G H : Type} [Group G] [Group H] {n m b t : ℕ}
open GIE.Actions GIE.Arrays

structure Entry where
  n : ℕ
  b : ℕ
  m : ℕ
  t : ℕ
  fits : b ≤ t
  G : Type
  [group : Group G]
  D : Acting G n t
  ρ : G →* Maps m
  i : Fin m
  j : Fin m
  P : Frame n b
  Q : Frame n b
  z : GeneratorCoset (Maps b)

attribute [instance] Entry.group

namespace Entry

variable (q : Entry)

abbrev K := listGroup q.z.generators

def localGroup : Candidate q.b q.t :=
  ⟨q.z,(GammaHat.perm (by simpa using q.fits : Fintype.card (Fin q.b) ≤ q.t)).subgroup _⟩

def E := q.localGroup.acting q.D.degree

def product := together q.D q.E

def action := attached q.ρ q.D.embedding q.E.embedding

def target : Frame q.n q.b := fun x y => q.Q x (q.z.rep⁻¹ y)

def solutions : Set q.G :=
  {g | q.ρ g q.j = q.i ∧ ∃ r ∈ q.z.solutions, Align q.P q.Q (q.D.embedding g) r}

def problem := q.product.strings (RightAction.ofPerm q.action)
  (color q.i q.P) (color q.j q.target)

def passes (u : q.G × q.K) :=
  ∀ y, color q.i q.P y = color q.j q.target ((q.action u)⁻¹ y)

theorem condition (g : q.G) (r : q.K) :
    q.passes (g,r) ↔ q.ρ g q.j = q.i ∧ Align q.P q.Q (q.D.embedding g) (r.val * q.z.rep) := by
  apply (match_colors q.i q.j q.P q.target (q.ρ g) (q.D.embedding g) r.val).trans
  apply and_congr_right
  intro _
  constructor
  · intro h x y
    simpa [target] using h x (q.z.rep y)
  · intro h x y
    simpa [target] using h x (q.z.rep⁻¹ y)

theorem project : (MonoidHom.fst q.G q.K) '' {u | q.passes u} = q.solutions := by
  ext g
  constructor
  · rintro ⟨⟨a,r⟩,hr,rfl⟩
    obtain ⟨v,z⟩ := (q.condition a r).mp hr
    exact ⟨v,_,Fiber.in_old rfl r,z⟩
  · rintro ⟨v,r,hr,e⟩
    obtain ⟨u,rfl⟩ := Candidate.pulls (a := q.localGroup) hr
    exact ⟨(g,u),(q.condition g u).mpr ⟨v,e⟩,rfl⟩

variable {l : ℕ} (S : Backend.Tables l)

def reply := ((q.problem.result S).answer).map (GeneratorCoset.project (MonoidHom.fst q.G q.K))

theorem correct : answers (q.reply S) = q.solutions := by
  have e : answers (q.problem.result S).answer = {u | q.passes u} := (q.problem.result S).exact
  rw [← q.project,← e,reply]
  cases (q.problem.result S).answer with
  | none => exact (Set.image_empty _).symm
  | some z => exact GeneratorCoset.project_correct _ _

end Entry

end GIE.Pasting
