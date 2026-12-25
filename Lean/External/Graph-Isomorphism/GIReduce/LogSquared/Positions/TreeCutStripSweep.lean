module

public import GIReduce.LogSquared.Positions.TreeCutStripData

@[expose] public section

/-!
# Sequential comparison of presented blocks over possibly different fields
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
variable {K I S : Type} [Group K] [Group S] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (f : K →* ((∀ i, T i) × S))

variable {p : ℕ} [Fact p.Prime] [Finite K] [DecidableEq K] [Group.IsSolvable S]
    {P : Type} [Fintype P] [DecidableEq P] (D : Domain K P)
    (l : List I) (hl : ∀ i, i ∈ l) (hp : IsPGroup p f.ker)

variable {G : Type} [Group G] [Finite G] (j : G →* K) (hj : Function.Injective j)
    (u : Supply (ZMod p) K)

def testComponent (b : Component p G) (z : Tools b K) :
    LocalTest (slotReply b.F p f) (slotPrice b.F p f) (componentSet b) (componentSize b) := by
  letI := charP_of_injective_algebraMap (algebraMap (ZMod p) b.F).injective p
  intro B t
  exact rename (reduceRaw f D l hl hp z.supply u z.split (j.comp B.subtype)
    (hj.comp Subtype.val_injective) (stripRestrict b.A B) (b.u ∘ B.subtype)
    (b.a ∘ B.subtype) (b.d ∘ B.subtype) (raw_restrict b.A b.u b.a b.d b.laws B)
    b.m (rawMove b.A b.u b.a b.d b.n t⁻¹))
    (raw_local b.A b.u b.a b.d b.m b.n b.laws B t)

variable {J : Type} (b : J → Component p G)

abbrev componentsReply := familyReply (fun i => slotReply (b i).F p f)
abbrev componentsPrice := familyFee (fun i => slotPrice (b i).F p f)
def componentsSet (r : List J) := common (fun i => componentSet (b i)) r
def componentsCost (r : List J) := (r.map (fun i => componentSize (b i))).sum

def sweepComponents (z : ∀ i, Tools (b i) K) (s : Passive.Seeds G) (r : List J) :
    Plan (componentsReply f b) (componentsPrice f b) (componentsSet b r) (componentsCost b r) :=
  compareAll _ _ _ _ (fun i => testComponent f D l hl hp j hj u (b i) (z i)) s r

end Cut

end Mixed
end GI.LogSquared.Positions
end

