module

public import GIReduce.Bound.LogSquared.Selected.Route
public import GIReduce.Abelian.Preliminary.Quartic.Match.Order
public import GIReduce.Abelian.Preliminary.Quartic.Centers.Selected

@[expose] public section

/-!
# First match using the selected rows of the reached chart
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Selected
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open Focused
universe v z

open GI.Abelian GI.Abelian.Preliminary GI.Abelian.Preliminary.Match
open GI.Abelian.Preliminary.Match.Motion GI.FiniteAlgebra.Transport Track

variable {H G Q I : Type} [Group H] [Group G] [Group Q] [DecidableEq H] [DecidableEq I]
    [Fintype I] {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    {n d s b : ℕ} {j : Internal d} {R : Frame j} {c : Rules} {l t A work calls : ℕ}
    {B : Branch.{v,z,0}} {x : B.Node}
    (C : Cover.Chart H Q I n) (r : Request H) (M : Lifts C.top r.left)
    (q : H →* G) (gate : Prop) (go : B.Calls (reply (F := R) (c := c) (w := l) (u := t)) x)
    (hc : C.Valid q π e) (m : Moves π e) (hp : Function.Surjective π)
    (uniform : ∀ i j, Nonempty (K i ≃* K j)) (nontrivial : ∀ i, Nontrivial (K i))
    (hg : GammaHat d G) (U : Numbered d s Q)
    (gens : List H) (full : listGroup gens = ⊤)
    {v₀ : I → ℕ} (adm : ∀ i, GI.Abelian.Preliminary.Admissible (K i) (v₀ i))
    (main : GI.CFSG) [Finite Q] {width : ℕ} (path : Reaches R b (state K v₀ Q width n s))
    (P₀ : Early.Space R c l t A b) (T : TablesAt R c l t A work calls) (fee : ℕ)
    (normalized : gate → r.Normalized q π e)

def first : Stages.FirstStep C q gate go (cost (Early.degree j b) fee work)
    (Route.count (Early.degree j b) (Early.degree j b) calls) (C.firstTest r M) := by
  intro selected
  let δ := (hc.selected_iff.mp selected).choose
  let E := hc.selectedRows
  letI : ∀ i, (E i).Characteristic := hc.selectedRows_characteristic selected uniform
  have accepted : ∀ i, Heavy.Accept (E i) := hc.selectedRows_accepted selected uniform
  letI := m.accepted accepted
  let rows : Match.Common π e (K δ) := ⟨m,fun i => (uniform i δ).some,nontrivial δ⟩
  let D := Boards.motion hc accepted rows gens full C.rowNumber hp
  have hl : ∀ i, Nat.clog 2 (Nat.card (K i)) ≤ R.maxLog :=
    fun i => (bits_le K i).trans path.localOrder
  exact route D C r M q gate go hc m accepted hg U main path P₀ T fee le_rfl
    (positions adm) (Boards.all_rows hc accepted rows gens full hg main δ adm uniform)
    (Boards.width_log hc accepted rows gens full hg main hl) le_rfl normalized

end GI.LogSquared.Wide.Selected
end
