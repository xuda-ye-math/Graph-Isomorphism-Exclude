module

public import GIReduce.LogSquared.Coordinates.ScalarLabels
public import GIReduce.LogSquared.Coordinates.Joined

@[expose] public section

/-!
# The kernel test for a joined family
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section

open Join
variable {F G U X J : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {Y : X ⊕ J → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module F (Y i)]
    {M : TensorMotion F (fun i => Y (.inl i)) G}
    {σ : ∀ j, Normalized F G (Y (.inr j))}
    {T : SimpleSlots M} (P : Moving T) (L : ∀ j, LineBasis (projectiveFour (σ j).toProjectiveRight))
    [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [∀ i, Module.Finite F (Y i)] {ρ : LinearRight F G U} (R : Realization Y M σ ρ)

namespace Moving

variable [DecidableEq F] (hd : 0 < finrank F U)

theorem invisible (g : G) (hs : ∀ a, T.labels.act a g = a)
    (hl : ∀ j a, (L j).labels.act a g = a) (hf : ∀ x, M.π g x = x)
    (hc : ∀ x, ∃ c : F, ∀ v, M.fourth.move g v x = c • v x)
    (a : (P.joined L R hd).I) : (P.joined L R hd).labels.act a g = a := by
  let Q := (P.slots R).refinement
  let S := Join.scheme T L R
  let b := Q.prior S (SlotData.positive hd) a
  let l := Q.more S (SlotData.positive hd) a
  funext k
  change X ⊕ J at k
  cases k with
  | inl x =>
    obtain ⟨c,he⟩ := hc x
    exact Prod.ext (congrFun (hs (Join.simple T L b)) x)
      (Q.send_scalar l g (.inl x) (congrArg Sum.inl (hf x)) c
        (fun v => he (fun j => v (.inl j))))
  | inr j =>
    exact Prod.ext (hl j (b (.inr j))) (Q.send_empty l g (.inr j) rfl)

end Moving
end

end GI.LogSquared.Coordinates

