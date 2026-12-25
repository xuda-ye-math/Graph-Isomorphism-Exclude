module

public import Isomorphism.LogSquared.DigitRAM.Step
public import Isomorphism.First.Quartic.Projection.Wide.Recover
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Fold
public import Isomorphism.LogSquared.AffineRAM.Budget

@[expose] public section

/-! # Realizing the adaptive sweep by a sequence of digit comparisons -/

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

abbrev node (n : ℕ) : Station :=
  ⟨d,t,(n+2)/(n+2).minFac,(n+2).minFac,Nat.minFac_prime (by omega)⟩

abbrev data (n : ℕ) := (Cyclic.sweep t K h n).data
abbrev state (n : ℕ) := pairs t (data K t h n)

theorem aligned_at (n : ℕ) : answers (data K t h n).answer ⊆ (node t n).W := by
  let p := (n+2).minFac
  let m := (n+2)/p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have he : m*p = n+2 := Nat.div_mul_cancel (Nat.minFac_dvd _)
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at he; omega)
  have hl : m ≤ n+1 := by have := Nat.mul_le_mul_left m hp.two_le; omega
  exact fun y hy => (((Cyclic.sweep t K h n).exact_pairs y).mp hy).2.2 m hm hl

def turn (n : ℕ) := (node t n).log K (data K t h n) (aligned_at K t h n)

def log := (List.finRange t.J.degree).flatMap (fun i => turn K t h i.val)

theorem next (n : ℕ) : data K t h (n+1) =
    (node t n).out K (data K t h n) (aligned_at K t h n) := by
  rw [data,Cyclic.sweep]
  rfl

theorem compact (n : ℕ) {z} (e : (data K t h (n+1)).answer = some z) :
    z.generators.length ≤ (t.points+t.points)^2 := by
  rw [next] at e
  exact Cyclic.step_length _ _ _ _ _ _ _ e

def size :=
  let m := t.points + t.points
  (state K t h 0).length + (Payload.listBound m + Payload.permBound m + 1)

theorem small (j : ℕ) : (state K t h j).length ≤ size K t h := by
  cases j with
  | zero => exact Nat.le_add_right _ _
  | succ n =>
    apply le_trans _ (Nat.le_add_left _ _)
    let m := t.points + t.points
    unfold state GI.RAM.QuarticProjection.Cyclic.pairs Pullback.reply
    cases e : (data K t h (n+1)).answer with
    | none => exact Nat.le_add_left 1 _
    | some z =>
      let v := z.project (Wreath.square t.faithful)
      change (true :: (Payload.cosetCodec m).put v).length ≤ _
      rw [List.length_cons]
      apply Nat.add_le_add_right (Payload.coset_length v _) 1
      rw [show v.generators = z.generators.map (Wreath.square t.faithful) from rfl,
        List.length_map]
      exact compact K t h n e

end Run

end GI.LogSquared.DigitRAM
end
