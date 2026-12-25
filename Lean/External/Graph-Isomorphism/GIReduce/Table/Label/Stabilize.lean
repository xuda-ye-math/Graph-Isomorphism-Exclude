module

public import GIReduce.Table.Label.Build

@[expose] public section

/-!
# From a small orbit to a subgroup scheme

The orbit action can be a subset action on the points, on the
clusters, or the action on a tuple of points inside a cluster. Its
stabilizer must contain the auxiliary elements fixing all active points.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed GI.Sift

variable {G H X : Type} [Group G] [Group H] [DecidableEq X] {s d n W cap b c : ℕ}
    {R : Numbered d s G} {M K T : Subgroup H} {A : Finset (Fin n)}
    {ρ : RightAction H (Fin n)} (S : Scope R H) {m : Name M}
    {τ : RightAction H X} {x : X} (h : Capped m τ x cap)

def Capped.stabilize : Name (M ⊓ τ.stabilizer x) :=
  (Name.mk (schreierList τ x m.gens (stages τ x m.gens cap)) h.generated).shorten S

theorem Capped.stabilize_length : (h.stabilize S).gens.length ≤ s ^ 2 :=
  Name.shorten_length S _

namespace Input

variable (z : Input ρ A M K T) (h : Capped z.actors τ x cap)
    (ht : T ⊓ ρ.atPoints A ≤ τ.stabilizer x)

def stabilize : Input ρ A (M ⊓ τ.stabilizer x) (T ⊔ (M ⊓ τ.stabilizer x)) T :=
  ⟨z.domain.reduce inf_le_left (le_inf z.domain.lower ht),h.stabilize S,z.common⟩

def refinement : Refinement M K (M ⊓ τ.stabilizer x) (T ⊔ (M ⊓ τ.stabilizer x)) where
  lower := h.stabilize S
  upper := z.common.join S (h.stabilize S)
  reps := stages τ x z.actors.gens cap
  valid := h.reps
  le := z.domain.below
  next := le_sup_right
  reach := z.domain.reaches _

def step (hs : s ^ 2 ≤ W) (hw : cap ≤ W)
    (child : Built (M ⊓ τ.stabilizer x) (T ⊔ (M ⊓ τ.stabilizer x)) d W A.card b)
    (hb : cap * b ≤ c) : Built M K d W A.card c :=
  Built.refine (z.refinement S h)
    ((h.stabilize_length S).trans hs) ((z.common.join_length S _).trans hs) (h.length.trans hw)
    (fun he => by rw [he,z.domain.upper]) child ((Nat.mul_le_mul_right _ h.length).trans hb)

end Input

end GI.Tables.Label
