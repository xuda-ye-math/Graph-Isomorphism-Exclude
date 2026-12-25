module

public import Isomorphism.LogSquared.DigitRAM.Image
public import GIReduce.Bound.LogSquared.ScalarTable.Sweep

@[expose] public section

/-! # Recovering the initial lifted coset through the compact comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Tables.Fixed GI.LogSquared.Cyclic GI.FiniteAlgebra.Transport
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

open GI.RAM.ShortRead
open GI.Faithful.Window
open GI.LogSquared.ProjectionRAM
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear
open GI.RAM.First.Quartic.LabelScheme
open GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine.ShortDomain
open GI.Quartic.Large.Linear.Jobs.ChartRAM
open GI.RAM.Quartic
namespace Base
variable (K : Cyclic.Block) {d n : ℕ}
open GI.RAM.ShortRead.Second (answer)
open GI.LogSquared.ScalarTable (small)
variable {δ m : α → ℕ} (q : ∀ i, TopQuestion (δ i))
    (π : ∀ i, (q i).J.cover.group →* Perm (m i))

def first (t : TopQuestion d) (u : t.J.cover.group →* Perm n) :=
  call (t.plain.left.project (small t u)) (t.plain.right.project (small t u))

variable (hm : Num Γ m) (r : Readable (Γ := Γ) q π)
    (p : ShortRead.Packet Γ (fun i => (q i).packet))
include hm r p

theorem plain :
    Plays Γ (fun i => [(first (q i) (π i)).event K])
      (fun i => answer (q i).plain (ScalarTable.plain (q i) (π i) (Central.engine K))) := by
  have u := ShortRead.parseExact (p := fun i => (q i).plain.packet)
    (QuarticProjection.Wide.plain_packet (t := q) p)
  let l := fun i => (q i).plain.left
  let z := fun i => (q i).plain.right
  let f := fun i => small (q i) (π i)
  let n := fun i => (q i).q + (q i).q * m i
  have hn : Num Γ n := p.blocks.add (p.blocks.mul hm)
  have a := image q π hm r p.blocks l u.left
  have b := image q π hm r p.blocks z u.right
  have w := QuarticProjection.numbered (t := q) p l u.left
  have c : Word Γ (fun i => Pullback.coset (q i).faithful (l i)) := Word.append w.gens w.rep
  have h := p.blocks.add (p.blocks.mul p.degree)
  apply (intersection K (fun i => (l i).project (f i))
    (fun i => (z i).project (f i)) hn a b).finish
  intro β e hw
  exact Replies.pullAnswer (fun i => (q (e i)).faithful)
    (fun i => MonoidHom.id (Perm (n (e i)))) (fun i => (q (e i)).faithful_injective)
    (fun _ => Function.injective_id) (h.reindex e) (hn.reindex e)
    (fun i => f (e i)) (fun i => l (e i))
    (fun i => (ScalarTable.meet (q (e i)) (π (e i)) (Central.engine K)).1)
    (c.reindex e) (a.reindex e) (hw.congr fun i => WindowCall.plain_reply _)

end Base

end GI.LogSquared.DigitRAM
end
