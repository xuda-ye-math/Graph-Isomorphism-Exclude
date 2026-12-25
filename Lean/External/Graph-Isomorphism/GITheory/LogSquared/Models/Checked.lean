module

public import GITheory.LogSquared.Models.Tags

@[expose] public section

/-!
# What an accepted field and group tag deliver
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

variable {G : Type} [Group G] [DecidableEq G] [DecidableEq T]

def Checked (u : List T) (w : CoverTable G) : Prop :=
  let _ := w.equal
  ∃ R, w.run u = some R ∧ Nonempty (Central G ≃* T) ∧
    ∃ p : G →* T, project R = ⇑p ∧ Function.Surjective p ∧ p.ker = Subgroup.center G ∧
      (∀ t, p (lift R w.rows t) = t) ∧ (∀ t g, g ∈ fiber R w.rows t ↔ p g = t)

theorem run_iff {u : List T} (hu : ∀ x, x ∈ u) (w : CoverTable G) :
    (w.run u).isSome = true ↔ Checked u w := by
  let _ := w.equal
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨R,hr⟩
    obtain ⟨e,_⟩ := identify_sound hu (central_all w.all) hr
    exact ⟨R,hr,⟨e.symm⟩,w.sound hu hr⟩
  · rintro ⟨R,hr,_⟩
    exact ⟨R,hr⟩

variable [DecidableEq F] [Finite F] {b : Parameter}

def accepts (u : List T) (s : CoverTable F) (b : Parameter) : Tag F b.m → Bool
  | .sl => ((special s b.m).run u).isSome
  | .sp => ((spTable s (b.m/2)).run u).isSome
  | .su => ((suTable s b.m (b.p^(b.a/2))).run u).isSome
  | .quad A => ((orthogonalTable s A).run u).isSome

def Certified (u : List T) (s : CoverTable F) (b : Parameter) : Tag F b.m → Prop
  | .sl => Checked u (special s b.m)
  | .sp => Checked u (spTable s (b.m/2))
  | .su => Checked u (suTable s b.m (b.p^(b.a/2)))
  | .quad A => Checked u (orthogonalTable s A)

theorem accepts_iff {u : List T} (hu : ∀ x, x ∈ u) (s : CoverTable F) (t : Tag F b.m) :
    accepts u s b t = true ↔ Certified u s b t := by
  cases t <;> exact run_iff hu _

end GI.LogSquared.Models

