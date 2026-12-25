module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Abelian.Step
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Series

@[expose] public section

/-!
# Safety throughout a solvable prefix of the row image

Every lifted endpoint contains the kernel of the row projection. Hence
the invisible subgroup acts trivially on the current row set and on all
conjugation labels. Solvability is used only in the image to certify the
abelian factors. The presentation keeps its independent class parameter.
-/

namespace GI.Vector.Homogeneous.Terminal.Safe

open GI.Faithful GI.Tables GI.Tables.Fixed GI.ChiefStep

variable {G H L : Type} [Group G] [Group H] [Group L] {d s k l : ℕ}
    {x : ImageTask d l} {R : Numbered k s G} {r : Rates} {B U : Node x}

theorem lower (D : Projection k s x.b H x.P) (S : Scope R H)
    (t : Tables.Input G) (hk : 1 ≤ k) (T : Prefix B U)
    (hu : Group.IsSolvable U.group) (next : Row.At D R r t U)
    (μ : G →* L) (hi : μ.ker ≤ S.embed.range)
    (hf : μ.ker.comap S.embed ≤ D.project.ker)
    (hs : ∀ f, Fixed.Sound t f next) (hn : Row.SafeSolver μ S next) :
    Row.SafeSolver μ S (Row.lower D S t hk T hu next) := by
  induction T with
  | @one B U h =>
    intro n ρ hb c hc hv
    let A := D.factor (B.factor U h)
    let := A.membership S
    let := (Pull.abelian D.project D.onto).mpr (B.chief_abelian U h hu)
    have fixed := (hf.trans (D.project.ker_le_comap B.group)).trans hb
    have upper := hf.trans (D.project.ker_le_comap U.group)
    dsimp only [Row.lower]
    exact charge (abelianStage S (A.orbits ρ) r t hk (A.lifts S) c hi fixed hc hv
      hb upper next hs hn)
  | join low high il ih =>
    intro n ρ h c
    dsimp only [Row.lower]
    exact il _ _ (fun f => Row.lower_sound D S t hk high hu next f (hs f))
      (ih _ _ hs hn) ρ h c

end GI.Vector.Homogeneous.Terminal.Safe
