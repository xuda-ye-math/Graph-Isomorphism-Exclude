module

public import GIReduce.LogSquared.Explicit.Answer

@[expose] public section

/-!
# Closing arbitrary returned lifts under the full denominator
-/

namespace GI.LogSquared.Explicit

variable {v : ℕ} {c : Cover (Fin v)}

def projected (c : Cover (Fin v)) (r : Reply c) : Set c.denote :=
  (GeneratorCoset.interpret (r.map (GeneratorCoset.project c.project))).solutions

/-- A list of lifts need only generate the desired image before normalization. -/
noncomputable def close (c : Cover (Fin v)) (r : Reply c) : Reply c :=
  r.map fun a => ⟨compressGenerators (a.generators ++ c.relations),a.rep⟩

theorem close_exact (c : Cover (Fin v)) (r : Reply c) :
    Complete c (projected c r) (close c r) := by
  cases r with
  | none =>
    refine ⟨?_,fun a h => by contradiction⟩
    exact (Set.preimage_empty (f := c.project)).symm
  | some a =>
    constructor
    · change RightSet (listGroup (compressGenerators (a.generators ++ c.relations))) a.rep =
        c.project ⁻¹' RightSet (listGroup (a.generators.map c.project)) (c.project a.rep)
      rw [listGroup_compressGenerators]
      exact (LiftSpec.of_list a.generators).coset a.rep
    intro b hb
    cases Option.some.inj hb
    have h := compressGenerators_length c.group.subtype c.group.subtype_injective
      (a.generators ++ c.relations)
    exact (show (compressGenerators (a.generators ++ c.relations)).length ≤ v^2 by
      simpa [Nat.pow_two] using h).trans (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem close_correct (c : Cover (Fin v)) {r : Reply c} {S : Set c.denote}
    (h : projected c r = S) : Complete c S (close c r) :=
  h ▸ close_exact c r

/-- Two arbitrary lifted cosets are valid for the internal intersection solver
after appending the denominator. Neither input list has to contain it. -/
def internal {t : ℕ} (h : GammaHat t c.denote) (a b : GeneratorCoset c.group) :
    Faithful.Internal t where
  degree := v
  cover := c
  classBound := h
  left := ⟨a.generators ++ c.relations,a.rep⟩
  right := ⟨b.generators ++ c.relations,b.rep⟩
  left_full := (LiftSpec.of_list a.generators).contains
  right_full := (LiftSpec.of_list b.generators).contains

theorem internal_correct {t : ℕ} (h : GammaHat t c.denote) (a b : GeneratorCoset c.group)
    (r : Reply c) (hr : (internal h a b).Good r) :
    Complete c (projected c (some a) ∩ projected c (some b)) r := by
  refine ⟨hr.1.trans ?_,fun x e => (hr.2 x e).trans (Nat.pow_le_pow_left (Nat.le_succ _) _)⟩
  exact congrArg₂ (fun s t : Set c.group => s ∩ t)
    ((LiftSpec.of_list a.generators).coset a.rep)
    ((LiftSpec.of_list b.generators).coset b.rep)

end GI.LogSquared.Explicit

