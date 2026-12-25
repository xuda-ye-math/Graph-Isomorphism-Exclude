module

public import Isomorphism.First.Caller.Wreath.Branches

@[expose] public section

/-!
# A short-layer solver after transport and alignment

The concrete code is independent of the price schedule and of the
choice of compatible caller port. Failed matches use no service.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Short

open GI.Tables GI.RAM

def combine {deg k : ℕ} {r : Rates} (P : Layers.Match (deg+12))
    (S : Layers.Send deg k r) : Layers.Short deg k r where
  code := branch P.program S.code
  A := P.A + S.A + 4
  b := max P.b S.b
  run := by
    intro d w h hf f valid n m ρ σ p a c u hd hc D raw x hs hw
    obtain ⟨t,run,bound⟩ := select P S f valid p a c u hd hc hs hw
    exact ⟨t,run,bound.trans (estimate _ _ _ _ _ _ (by unfold Orbits.cost; omega))⟩

noncomputable def build (deg k : ℕ) (r : Rates) (hk : deg+13 ≤ k) : Layers.Short deg k r :=
  combine (Match.build (deg+12)) (Send.build deg k r hk)

noncomputable def program (deg : ℕ) :=
  branch (Match.build (deg+12)).program (First.Blocks.engine deg).code

theorem build_code (deg k : ℕ) (r : Rates) (hk : deg+13 ≤ k) :
    (build deg k r hk).code = program deg := rfl

theorem available (deg k : ℕ) (r : Rates) (hk : deg+13 ≤ k) : Nonempty (Layers.Short deg k r) :=
  ⟨build deg k r hk⟩

end GI.Graph.FirstPlans.Frame.Layers.Short
