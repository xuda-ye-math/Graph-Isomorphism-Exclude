module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Routes.Network

@[expose] public section

/-!
# Cost and mass ledgers with global callbacks

A snapshot contributes no additional work or calls. Consequently
the bounds for the local dialogue transfer without any duplication
of charges or substitution of a worst-case callback price.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Bridge

open GI.Bound GI.Tasks

variable {d : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u} {C c : Rules}
    (B : R.Bridge F C c) {a k b : ℕ} {ht : F.Exact} {hd : 5 ≤ d} {r : Tables.Rates}
    (A : GI.Faithful.Inflated.AffineSolver d k) (ha : A.Priced b) (fee : ℕ)
    (L : Router u a r c)
    (recursiveCalls : ∀ p : F.Pending ht hd k, R.ShortProgram C p.Reply)
    (f : R.ShortAnswers C)


theorem network_length :
    ((B.network A ha fee L recursiveCalls).visits f).length ≤ (7+6*F.taskMass)*2 := by
  rw [B.network_visits]
  exact F.routed_length _ _ _ _ _ _ _ _

theorem network_allowance :
    (((B.network A ha fee L recursiveCalls).visits f).map Pending.allowance).sum ≤ 2^18 * F.taskMass := by
  rw [B.network_visits]
  exact F.routed_allowance _ _ _ _ _ _ _ _

theorem network_equations :
    (((B.network A ha fee L recursiveCalls).visits f).map Pending.equations).sum ≤ 12 * F.taskMass := by
  rw [B.network_visits]
  exact F.routed_equations _ _ _ _ _ _ _ _

theorem network_priced (p : Monomial) :
    let n := p.eval (Scales.mk d).F u.measure
    let D := B.network A ha n L recursiveCalls
    D.body.localCost f ≤ (Router.work b a r p).eval (Scales.mk d).F u.measure +
      ((D.visits f).map (fun q => (recursiveCalls q).localCost f)).sum ∧
    (D.body.requests f).length ≤ (Router.calls a r).eval (Scales.mk d).P u.measure +
      ((D.visits f).map (fun q => ((recursiveCalls q).requests f).length)).sum := by
  intro n D
  rw [D.work,D.calls]
  have hh := F.routed_priced ht hd A ha p L (snapshot recursiveCalls f) (B.see f)
  dsimp only [D,n]
  rw [B.network_view]
  simp only [snapshot,Query.localCost,Query.requests,List.length_nil,List.sum_map_zero,
    Nat.add_zero] at hh
  exact ⟨Nat.add_le_add_right hh.1 _,Nat.add_le_add_right hh.2 _⟩

end GI.Faithful.Ordinary.Frame.Bridge
