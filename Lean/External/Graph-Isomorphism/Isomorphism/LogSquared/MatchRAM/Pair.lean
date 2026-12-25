module

public import Isomorphism.LogSquared.MatchRAM.Candidates
public import GIMachine.First.Atom.Pointwise.Columns
public import GIMachine.First.Lift.Action

@[expose] public section

/-! # The product action as consecutive permutation blocks -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay
variable {a b : α → Deck} {x y : ∀ i, (a i).G} {l : ∀ i, List (a i).G}

def join (s t : Deck) : s.G × t.G →* Perm (s.n+t.n) :=
  (First.Lift.block s.n t.n).comp (s.act.prodMap t.act)

theorem joint_injective (s t : Deck) : Function.Injective (join s t) := by
  intro x y h
  have e := Equiv.Perm.sumCongrHom_injective (finSumFinEquiv.permCongrHom.injective h)
  exact Prod.ext (s.inj (congrArg Prod.fst e)) (t.inj (congrArg Prod.snd e))

def pair (s t : Deck) : Deck :=
  ⟨s.G × t.G,inferInstance,inferInstance,s.n+t.n,join s t,joint_injective s t,
    s.rows ×ˢ t.rows,fun z => List.mem_product.mpr ⟨s.all z.1,t.all z.2⟩⟩

theorem pair_mark (w : Ready Γ a) (v : Ready Γ b)
    {p : ∀ i, (a i).G × (b i).G}
    (h : Mark Γ a (fun i => (p i).1)) (g : Mark Γ b (fun i => (p i).2)) :
    Mark Γ (fun i => pair (a i) (b i)) p :=
  Atom.Pointwise.join_table (w := fun i => join (a i) (b i) (p i)) w.size v.size h g
    (fun _ => First.Lift.left _) (fun _ => First.Lift.right _)

end GI.LogSquared.Wide.Wire.MatchPlay
end
