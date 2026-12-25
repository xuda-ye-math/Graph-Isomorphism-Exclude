module

public import Isomorphism.LogSquared.StackRAM.Root

@[expose] public section

/-!
# A local replay interface for the installed network

Stack initialization, ordered traversal and the root visit bound
are internal. The obligations concern local actions at reached
nodes and the sizes of their input and returned value.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

open GI.Faithful.Layer
universe i

variable {main : GI.CFSG} {p u l a b m : ℕ}
    (S : ∀ d hd, Networks.{i} main (d := d) hd c w u l a b m)

open GI.Quartic.OrdinaryRAM (Reach)

def reachedTree (x : Job) (h : Stair.Hard x.F x.hd c) : Job.TaskTree.{i} x c w u :=
  (S x.d x.hd).build x.j x.F x.exact
    (x.F.mass_positive.mpr h.residual.1) h

theorem reached_balanced (x : Job) (h : Stair.Hard x.F x.hd c) :
    (reachedTree S x h).program.Balanced :=
  (S x.d x.hd x.j _ _ _ h).balanced _ _

def LocalNodes (P : Projections c w) (f : Responses) (e : ℕ) : Prop :=
  ∀ {β : Type} {Δ : Context β} (y : β → Job), Job.Reads Δ y →
    ∀ h : ∀ t, Stair.Hard (y t).F (y t).hd c,
    let A := fun t => reachedTree S (y t) (h t)
    ∃ (fmt : ∀ t, Job.Format (A t)) (M : β → ℕ) (R : β → Stack.Rule),
      Word Δ (fun t => (fmt t).read (A t).root) ∧ Num Δ M ∧ Stack.Uniform Δ R ∧
      ∀ t z, Reach (A t).program ((y t).supply P f e) (A t).root z →
        Stack.Visited (fmt t).wire (A t).program ((y t).supply P f e) (R t) (M t) z

theorem hard_of_nodes {P : Projections c w} {f : Responses}
    (nodes : LocalNodes S P f e) : Job.HardReplay (resumeAt S) P f e := by
  intro β Δ y hy h
  obtain ⟨fmt,M,R,start,room,law,visits⟩ := nodes y hy h
  apply Job.tree_replay (fun t => reachedTree S (y t) (h t))
  exact Job.root_of_visits main hy (fun t => reached_balanced S _ (h t))
    fmt start room law visits

variable (hc : c.prices.bits = Origin.bits w p) (hp : packetExponent ≤ (p+2)*42)
    (r : ℕ) (P : Projections c w) (e : ℕ)
    (D : Direct (cutoff (params c w e).domains))

theorem installed_nodes (proj : Projector P (k+1+1+1))
    (port : FaithfulPort (responses (family S hc hp r) P e D) (k+1+1+1))
    (nodes : LocalNodes S P (responses (family S hc hp r) P e D) e) :
    Explicit.Uniform :=
  installed_networks S hc hp r P e D proj port (hard_of_nodes S nodes)

end GI.LogSquared.Wide.Wire
end
