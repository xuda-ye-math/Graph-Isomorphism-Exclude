module

public import Isomorphism.LogSquared.DigitRAM.Plain

@[expose] public section

/-! # A charged program for an arbitrary visible cyclic extension -/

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

def script (t : TopQuestion d) (u : t.J.cover.group →* Perm n)
    (hu : u.ker = (t.J.powerCover 1).denominator) :=
  [(first t u).event K] ++ Run.log K t (ScalarTable.plain_exact t u (Central.engine K) hu)

theorem played (hm : Num Γ m) (r : Readable (Γ := Γ) q π)
    (p : ShortRead.Packet Γ (fun i => (q i).packet))
    (h : ∀ i, (π i).ker = ((q i).J.powerCover 1).denominator) :
    Plays Γ (fun i => script K (q i) (π i) (h i))
      (fun i => answer (q i) (ScalarTable.solve (q i) (π i) (h i) K).1) := by
  apply (plain K q π hm r p).bind (r := fun i => Run.log K (q i)
    (ScalarTable.plain_exact (q i) (π i) (Central.engine K) (h i)))
  intro β e hw
  exact Run.played K (q := fun i => q (e i)) (fun i =>
    ScalarTable.plain_exact (q (e i)) (π (e i)) (Central.engine K) (h (e i)))
    (ShortRead.parseExact (p.write.reindex e)) hw

open GI.LogSquared.ProjectionRAM.ModuleStep
def width (k : ℕ) := max ((ScalarTable.width k+1)*2) k

theorem priced {D N k : ℕ} (t : TopQuestion d) (u : t.J.cover.group →* Perm n)
    (hu : u.ker = (t.J.powerCover 1).denominator) (hd : d ≤ Listed.limit D N k)
    (hn : n ≤ d) (hs : t.J.degree ≤ N^6) :
    ModuleStep.Budget K (width k) 0 7 D N (script K t u hu) := by
  have hc : (first t u).width ≤ Listed.limit D N ((ScalarTable.width k+1)*2) := by
    have h := LogSquaredBudget.square_domain (k := ScalarTable.width k+1)
      (ScalarTable.wreath_bound t hd hn)
    exact h.trans (Nat.pow_le_pow_right
      ((by decide : 0 < 2).trans_le (LogSquaredBudget.domain_two D N)) (Nat.le_succ _))
  have he := hs.trans ((Nat.pow_le_pow_left (Nat.le_add_right N 2) _).trans
    (Exact.ordinary N D 6))
  exact (Budget.charge (K := K) _ hc).append (Run.priced K t
    (ScalarTable.plain_exact t u (Central.engine K) hu) hd he)

end Base

end GI.LogSquared.DigitRAM
end
