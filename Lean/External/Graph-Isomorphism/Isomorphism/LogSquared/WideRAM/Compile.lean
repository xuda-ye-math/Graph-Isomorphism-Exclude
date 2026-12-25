module

public import Isomorphism.LogSquared.WideRAM.Dispatch

@[expose] public section

/-!
# Compiling a second-pass resolver at the outer degree

The two invoked programs act on different problems. Only the top
projection sees a possibly enlarged class parameter. Both costs have
already been expressed at the original degree in this lemma.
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

namespace Phase

variable (x : Phase)

universe u
variable {ι : Type u} {k : ℕ} {Y : ι → Phase} {M a b : ι → ℕ} {p q : Program}

def param (Y : ι → Phase) (i : ι) := (Y i).d

theorem compile
    (localSize : Paid M (param Y) (fun i => (Y i).N))
    (left : Paid M (param Y) a) (right : Paid M (param Y) b)
    (top : ∀ i, (Y i).TopRun (k+1) p (a i))
    (child : ∀ i, (Y i).ChildRun (k+1) q (b i)) :
    Implements k M (param Y) (fun i => CoreRAM.header (Y i).d (Y i).question)
      (fun i => (Y i).result) := by
  let c := Paid.const M (param Y)
  have d : Paid M (param Y) (param Y) :=
    (Paid.scale M (param Y)).mono fun i => (Nat.le_add_right _ 2).trans (Scales.mk _).degree_le_P
  have count : Paid M (param Y) (fun i => (Y i).log.length) :=
    (c 2).mono fun i => (Y i).count
  have twice := (c 2).mul localSize
  have raw : Paid M (param Y) (fun i => (Y i).deck.body.length) :=
    (twice.add (c 1)).mono fun i => (Y i).body
  have size : Paid M (param Y) (fun i => (Y i).limit) :=
    (twice.add (c 2)).add ((localSize.pow 15).add (c 1))
  obtain ⟨P,A,e,run⟩ := dispatcher k p q
  have budget : Paid M (param Y) (fun i => (Y i).fee A e (a i+b i)) :=
    ((c 1).add ((c A).mul ((((d.add (c 1)).add size).add (c 1)).pow e))).add
      ((c 3).add (left.add right))
  let X := fun i => (Y i).deck
  have exec := fun i => run (Y i) (a i) (b i) (top i) (child i)
  have log := tape_bound (X := X) count size budget (fun i => (Y i).questions) exec
  exact install (X := X) (ok := fun y => ∃ z : Phase, z.deck = y) seen
    (fun i => ⟨Y i,rfl⟩) raw log budget exec

end Phase

end GI.LogSquared.Wide.Wire
end
