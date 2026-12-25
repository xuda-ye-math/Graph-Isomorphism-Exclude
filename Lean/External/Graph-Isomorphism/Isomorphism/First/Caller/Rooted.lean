module

public import Isomorphism.First.Caller.Frame

@[expose] public section

/-!
# Linking the table program to the rooted register convention

The register permutation is a transformation of the program itself.
It changes neither the number of steps nor any coefficient in the
public bound.
-/

namespace GI.Graph.FirstPlans.Frame

open GI.RAM

variable {deg : ℕ} (hd : 40 ≤ deg)

def rooted (I : PayloadImplementation (outer deg)) :
    PayloadImplementation (Rooted.channel deg hd) where
  program := I.program.rename (names deg)
  C := I.C
  a := I.a
  b := I.b
  execute := by
    intro d hd' w h hf
    obtain ⟨xs,hg,hl,run⟩ := I.execute d hd' w h hf
    refine ⟨xs,hg,hl,?_⟩
    intro s hs hw
    have h₀ : (s.rename (names deg).symm).reg (outer deg).slot = w.encode := by
      change s.reg (names deg 0) = _
      rw [slot_name hd]
      exact hw
    have hr := (run _ (ready hd hs) h₀).rename (names deg)
    rw [State.rename_set,show (outer deg).slot = 0 from rfl,slot_name hd,
      show (s.rename (names deg).symm).rename (names deg) = s from
        State.rename_symm (names deg).symm s] at hr
    exact hr

theorem rooted_program (I : PayloadImplementation (outer deg)) :
    (rooted hd I).program = I.program.rename (names deg) := rfl

theorem rooted_price (I : PayloadImplementation (outer deg)) :
    (rooted hd I).C = I.C ∧ (rooted hd I).a = I.a ∧ (rooted hd I).b = I.b := ⟨rfl,rfl,rfl⟩

theorem main (controller : Controller (Rooted.channel deg hd))
    (I : PayloadImplementation (outer deg)) : UniformGI :=
  main_of_payload_services controller (rooted hd I)

end GI.Graph.FirstPlans.Frame
