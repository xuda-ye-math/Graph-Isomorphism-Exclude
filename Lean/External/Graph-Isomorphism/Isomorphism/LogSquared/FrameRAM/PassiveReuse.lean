module

public import Isomorphism.LogSquared.FrameRAM.PassiveLayout

@[expose] public section

/-! # Reuse the parent permutation numbering on each translated terminal comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open DualAxis GI.LogSquared.Positions
variable {v : Node} {r W u : ℕ}

namespace Profile.Layout
variable {a : v.profile.Record r W u} (p : Profile.Layout a)
    (m : v.Model) (hr : 0 < r) (h : v.Unmarked)

abbrev includeAt : Full (a.view hr h.faithful).family.T a.Z →* v.Universe :=
  (1 : Full (a.view hr h.faithful).family.T a.Z →* ∀ i, v.v.P.T i).prod p.embed

theorem injective : Function.Injective (includeAt p hr h) :=
  fun _ _ e => p.faithful (congrArg Prod.snd e)

def chart : PassiveView.Chart (a.view hr h.faithful) where
  degree := v.degree
  perm := m.perm.comp (includeAt p hr h)
  inj := m.faithful.comp (injective p hr h)

theorem include_eq (x : v.H) :
    includeAt p hr h ((a.view hr h.faithful).job.incl x) = v.v.q.incl x := by
  apply Prod.ext
  · exact funext fun i => (h x i).symm
  · have e : p.embed (terminalMap a.action (v.passiveMap.rangeRestrict x)) = v.passiveMap x :=
      p.agrees _
    have y : v.passiveMap x = (v.v.q.incl x).2 := by
      rw [Node.passiveMap,Passive.perm,RightAction.toPerm_ofPerm]
      rfl
    exact e.trans y

theorem reuse (x : v.H) : (chart p m hr h).read x = v.act x :=
  (congrArg m.perm (include_eq p hr h x)).trans (m.agrees x)

end Profile.Layout

end Node

end GI.LogSquared.FrameRAM
end
