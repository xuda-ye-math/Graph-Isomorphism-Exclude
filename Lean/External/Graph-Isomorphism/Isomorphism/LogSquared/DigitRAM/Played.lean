module

public import Isomorphism.LogSquared.DigitRAM.Chain

@[expose] public section

/-! # A bounded fold implements all cyclic layers and restores the full coset -/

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

open GI.RAM.QuarticProjection.Cyclic (pairs)
namespace Run
variable {d : ℕ} (K : Cyclic.Block) (t : TopQuestion d) {b : t.plain.Reply}
    (h : t.plain.Exact b)

open GI.RAM.ShortRead.Second (answer)
open GI.RAM.QuarticProjection.Cyclic (points_num)
variable {δ : α → ℕ} {q : ∀ i, TopQuestion (δ i)}
    {v : ∀ i, (q i).plain.Reply} (hv : ∀ i, (q i).plain.Exact (v i))
    (p : ShortRead.Packet Γ (fun i => (q i).packet))
    (w : Word Γ (fun i => answer (q i).plain (v i)))
include p

theorem step : Fold.Turn Γ (fun i => (q i).J.degree)
    (fun i j => turn K (q i) (hv i) j.val) (fun i => state K (q i) (hv i)) := by
  intro β Δ e inc j hj hs
  have b : ShortRead.Packet Δ (fun i => (q (e i)).packet) :=
    ShortRead.parseExact (p.write.weaken inc)
  have hc := hj.add (Num.const Δ 2)
  have hp := Atom.Prime.factor hc (fun i => Nat.succ_pos _)
  have hm := Atom.Prime.divide hc hp
  have A := Station.read (fun i => node (q (e i)) (j i).val) b hm hp
  apply (A.step K (fun i => data K (q (e i)) (hv (e i)) (j i).val)
    (fun i => aligned_at K (q (e i)) (hv (e i)) (j i).val) hs).congr (fun _ => rfl)
  exact fun _ => rfl

include w in
theorem start : Word Γ (fun i => state K (q i) (hv i) 0) :=
  QuarticProjection.Wide.recover (t := q) p v w

include w in
theorem capacity : Num Γ (fun i => size K (q i) (hv i)) := by
  have n := points_num (t := q) p
  have m := n.add n
  have one := Num.const Γ 1
  have perm := (m.add one).add (m.mul (m.add one))
  have sq := (m.mul m).congr (n := fun i => ((q i).points + (q i).points)^2)
    (fun _ => (pow_two _).symm)
  have l := (sq.add one).add (sq.mul perm)
  exact (start K hv p w).length.add ((l.add perm).add one)

include w in
theorem played :
    Plays Γ (fun i => log K (q i) (hv i))
      (fun i => answer (q i) (Cyclic.finish (q i) K (hv i))) := by
  have a := Plays.fold (u := fun i => state K (q i) (hv i))
    (p := fun i j => turn K (q i) (hv i) j.val)
    (start K hv p w) p.degree (step K hv p) (capacity K hv p w)
    (fun i j _ => small K (q i) (hv i) j)
  apply a.finish
  intro β e hw
  exact QuarticProjection.Cyclic.finish (t := fun i => q (e i))
    (fun i => finalPairs (q (e i)) K (hv (e i))) ((points_num (t := q) p).reindex e) hw

end Run

end GI.LogSquared.DigitRAM
end
