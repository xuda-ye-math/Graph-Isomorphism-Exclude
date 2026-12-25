module

public import Isomorphism.LogSquared.TupleRAM.Options
public import Isomorphism.LogSquared.TupleRAM.Quotas
public import Isomorphism.LogSquared.ModelRAM.Regular
public import GIMachine.First.Affine.Chart.Letters.Last

@[expose] public section

/-! # Data needed to run the tuple tests on the covering group -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual

structure Quest where
  d : Presentation
  X : Type
  dec : DecidableEq X
  code : X → Bits
  u : Star.Listing X
  m : ℕ
  B : ℕ
  E : ℕ
  n : ℕ
  τ : RightAction d.G (Fin n)
  i : Fin n
  σ : RightAction d.G X

attribute [instance] Quest.dec

namespace Quest
variable (q : Quest)

def A : Star.Listing q.d.G := ⟨q.d.rows,q.d.table.all⟩
def choices := options q.u.elements q.m
def passes := Star.Residual.test q.A q.τ q.i q.σ q.B q.E
def chosen := pick q.A q.τ q.i q.σ q.u q.m q.B q.E

end Quest

structure Available (Γ : Formula.Context α) (q : α → Quest) : Prop where
  order : Num Γ (fun i => (q i).d.n)
  bounds : Num Γ (fun i => (q i).B)
  leaves : Num Γ (fun i => (q i).E)
  trials : Archive.Visible Γ (fun i => pack (q i).code) (fun i => (q i).choices)
  point : Num (Γ.bindFin fun i => (q i).d.n)
    (fun z => bit ((q z.1).d.rows.get z.2 ∈ (q z.1).τ.stabilizer (q z.1).i))
  fixes : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (j : ∀ z, Fin (q (e z)).d.n), Num Δ (fun z => (j z).val) →
    ∀ x : ∀ z, (q (e z)).X, Word Δ (fun z => (q (e z)).code (x z)) →
      Num Δ (fun z => bit ((q (e z)).σ.act (x z) ((q (e z)).d.rows.get (j z)) = x z))

end GI.LogSquared.Wide.Wire.TuplePlay
end
