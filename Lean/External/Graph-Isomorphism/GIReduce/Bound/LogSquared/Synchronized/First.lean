module

public import GIReduce.Bound.LogSquared.Synchronized.Route

@[expose] public section

/-!
# A single row for all selected marks without a surjectivity condition on each left coordinate
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Synchronized
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open GI.Abelian GI.Abelian.Preliminary GI.Abelian.Preliminary.Match
open GI.Abelian.Preliminary.Match.Motion GI.FiniteAlgebra.Transport Track Focused
universe v z
variable {H G Q I : Type} [Group H] [Group G] [Group Q] [DecidableEq H] [DecidableEq I]
    [Fintype I] {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    {n d s b : ℕ} {j : Internal d} {R : Frame j} {c : Rules} {l t A work calls : ℕ}
    {B : Branch.{v,z,0}} {x : B.Node}
    (C : Cover.Chart H Q I n) (z : Test H)
    (q : H →* G) (gate : Prop) (go : B.Calls (reply (F := R) (c := c) (w := l) (u := t)) x)
    (hc : C.Valid q π e) (m : Moves π e) (hp : Function.Surjective π)
    (uniform : ∀ i j, Nonempty (K i ≃* K j)) (nontrivial : ∀ i, Nontrivial (K i))
    (hg : GammaHat d G) (U : Numbered d s Q)
    (gens : List H) (full : listGroup gens = ⊤)
    {v₀ : I → ℕ} (adm : ∀ i, GI.Abelian.Preliminary.Admissible (K i) (v₀ i))
    (main : GI.CFSG) [Finite Q] {width : ℕ} (path : Reaches R b (state K v₀ Q width n s))
    (P₀ : Early.Space R c l t A b) (T : TablesAt R c l t A work calls) (fee : ℕ)
    (pos : 1 ≤ total v₀) (hm : total v₀ ≤ 2 * R.maxLog)
    (normalized : gate → (side q z.left).map π = (side q z.right).map π ∧
      z.left.rep = 1 ∧ π (q z.right.rep) = 1)

def first (selected : C.selected = true) : Fragment go (Tables.Answer H)
    (fun a => gate → (Cover.question (C.computed.action C) z.left z.right).Correct a)
    True 0 0 (Selected.cost (Early.degree j b) fee work)
    (Route.count (Early.degree j b) (Early.degree j b) calls) := by
  let δ := (hc.selected_iff.mp selected).choose
  let E := hc.selectedRows
  letI : ∀ i, (E i).Characteristic := hc.selectedRows_characteristic selected uniform
  have accepted : ∀ i, Heavy.Accept (E i) := hc.selectedRows_accepted selected uniform
  letI := m.accepted accepted
  let rows : Match.Common π e (K δ) := ⟨m,fun i => (uniform i δ).some,nontrivial δ⟩
  let D := Boards.motion hc accepted rows gens full C.rowNumber hp
  exact route D C z q gate go hc accepted hg U main path P₀ T fee le_rfl
    pos (Boards.all_rows hc accepted rows gens full hg main δ adm uniform) hm le_rfl normalized

end GI.LogSquared.Wide.Synchronized
end
