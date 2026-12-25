module

public import Isomorphism.SingleExponential.Auxiliary.Layers.Equation
public import Isomorphism.SingleExponential.Auxiliary.Double.Process
public import Isomorphism.SingleExponential.Auxiliary.History.Request
public import GIMachine.Auxiliary.SingleExponential.Layers.Counter

@[expose] public section

/-!
# A visit by successive quotients

Early exits are instructions on the original site or strict restarts.
On complete success surjectivity of the two label maps transfers the
universal conclusion back to the local coset.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite

variable {w : Site} {c : ℕ} (t : w.Prepared)

abbrev Decision (r : t.Ready) (c : ℕ) :=
  w.Task c ⊕ Record.Restart t.first t.second t.route.answer r.1

theorem all_labels (e : t.route.answer = Set.univ) :
    w.localPair.solutions w.source w.target = Set.univ := by
  rw [w.exact]
  apply Set.eq_univ_of_forall
  intro g
  obtain ⟨x,rfl⟩ := t.route.cut.onto g
  change x ∈ t.route.cut.relabel ⁻¹' w.goal
  rw [← t.labels,e]
  exact Set.mem_univ _

def acceptAt (r : t.Ready) (h : t.equation.claim r (t.initialRank+1)) : t.Decision r c :=
  .inl (w.terminal (w.accept (t.all_labels (t.equation.final_claim r h))))

structure Tests (c : ℕ) where
  base : ∀ (s : Site) (_ : Displayed s.x) (u : s.Prepared) (r : u.Ready),
    u.equation.BaseTest r (u.Decision r c)
  higher : ∀ (s : Site) (_ : Displayed s.x) (u : s.Prepared) (r : u.Ready)
    (i : ℕ), i < u.initialRank → u.equation.claim r (i+1) →
      u.equation.HigherTest r (u.Decision r c) i

namespace Tests

variable (a : Tests c) (d : Displayed w.x)
variable {t}

abbrev chain (t : w.Prepared) (r : t.Ready) :=
  t.equation.tests r (a.base w d t r) (a.higher w d t r)

def process : Process c := fun _ m u r => (a.chain m u r).finish (u.acceptAt r)

theorem yes (r : t.Ready) (h : (a.chain d t r).last.val = t.initialRank+1) :
    a.process w d t r = t.acceptAt r (h ▸ (a.chain d t r).last.property.2) :=
  (a.chain d t r).success (t.acceptAt r) h

theorem no (r : t.Ready) (h : (a.chain d t r).last.val < t.initialRank+1) :
    let s := a.chain d t r
    s.test s.last.val h s.last.property.2 = .stop (a.process w d t r) := by
  let s := a.chain d t r
  obtain ⟨z,hz⟩ := s.stalled h
  exact hz.trans (congrArg Trial.stop (s.failure (t.acceptAt r) h hz).symm)

end Tests

variable {α : Type} {Γ : Context α} {f : Components.entries.Steps c}
    {u : α → Site} {m : ∀ i, Displayed (u i).x} {b : ∀ i, (u i).Prepared}
    {r : ∀ i, (b i).Ready} {v : ∀ i, (b i).Visit ((u i).Task c)}

theorem Dispatch.full (input : Input f Γ u m)
    (packet : Word Γ (fun i => (b i).packet (r i)))
    (h : ∀ i, (b i).equation.claim (r i) ((b i).initialRank+1))
    (e : ∀ i, v i (r i) = (b i).acceptAt (r i) (h i)) :
    Dispatch f Γ u b v r := by
  let reply i := (u i).accept ((b i).all_labels ((b i).equation.final_claim (r i) (h i)))
  exact Dispatch.done packet (fun i => (u i).terminal (reply i)) e
    (handlesTerminal f reply (Replay.tag 0 input.site.translate))

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
