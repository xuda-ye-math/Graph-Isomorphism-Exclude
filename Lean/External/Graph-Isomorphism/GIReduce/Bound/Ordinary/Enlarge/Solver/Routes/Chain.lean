module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Routes.Price
public import GIReduce.Bound.Height.Equations.Resolve

@[expose] public section

/-!
# Resolving top-only elementary requests during the ordinary step

The resulting visit list contains the ordinary children, the
unresolved late projections, and only active equations in the
correct interval. The incumbent short service is the root service.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Bridge

open GI.Bound GI.Tasks

variable {d : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u} {C c : Rules}
    (B : R.Bridge F C c) {a k b : ℕ} {ht : F.Exact} {hd : 5 ≤ d} {r : Tables.Rates}
    (A : GI.Faithful.Inflated.AffineSolver d k) (ha : A.Priced b) (fee : ℕ)
    (L : Router u a r c)
    {v w : Monomial} {g : ∀ q : F.Open ht hd k, R.ShortProgram C q.Reply}
    (U : ∀ p : F.Pending ht hd k, Resolve v w g p)
    (f : R.ShortAnswers C)


abbrev applied := B.network A ha fee L (fun p => (U p).body)

def activeVisits :=
  ((B.applied A ha fee L U).visits f).flatMap (fun p => (U p).visits f)

theorem active_inside (q : F.Open ht hd k)
    (hq : q ∈ B.activeVisits A ha fee L U f) : q.Inside := by
  obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hq
  exact (U p).inside f (B.network_inside A ha fee L _ f p hp) q hq

theorem active_valid (hf : ValidShort f (B.applied A ha fee L U).body)
    (hg : ∀ q ∈ B.activeVisits A ha fee L U f, ValidShort f (g q) → q.Good ((g q).run f)) :
    u.Good ((B.applied A ha fee L U).body.run f) := by
  apply B.network_valid A ha fee L (fun p => (U p).body) f hf
  intro p hp h
  exact (U p).valid f (B.network_inside A ha fee L _ f p hp) h
    (fun q hq => hg q (List.mem_flatMap.mpr ⟨p,hp,hq⟩))

theorem active_length :
    (B.activeVisits A ha fee L U f).length ≤ (7+6*F.taskMass)*2 := by
  unfold activeVisits
  apply (Route.count_flat _ _ (n := 1) (fun p => (U p).length f)).trans
  rw [Nat.mul_one]
  exact B.network_length _ _ _ _ _ _

theorem active_allowance :
    ((B.activeVisits A ha fee L U f).map Open.allowance).sum ≤ 2^18 * F.taskMass :=
  (Route.charge_flat _ _ _ _ (fun p => (U p).charge f)).trans
    (B.network_allowance A ha fee L (fun p => (U p).body) f)

theorem active_equations :
    ((B.activeVisits A ha fee L U f).map Open.equations).sum ≤ 12 * F.taskMass :=
  (Route.charge_flat _ _ _ _ (fun p => (U p).equations f)).trans
    (B.network_equations A ha fee L (fun p => (U p).body) f)

end GI.Faithful.Ordinary.Frame.Bridge
