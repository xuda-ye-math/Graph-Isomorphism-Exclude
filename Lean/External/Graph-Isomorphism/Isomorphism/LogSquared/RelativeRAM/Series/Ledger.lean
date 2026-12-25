module

public import Isomorphism.LogSquared.RelativeRAM.Series.Dispatch

@[expose] public section

/-! # Composing ordered blocks of physical questions and recursive requests -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

variable {x : Fiber}
variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1)
    (r : Rates) (hd : 5 ≤ x.X.d)

structure Ledger (u : Node x) (trace : Script) (cap : ℕ) (calls : List Call) : Prop where
  exactLog : calls.flatMap Call.log = trace
  down : ∀ e ∈ calls, Allowed main he r hd u e
  bound : Stack.weight calls ≤ cap

namespace Ledger
variable {main he r hd} {u v : Node x} {s t : Script} {m n : ℕ} {a b : List Call}

theorem emit : Ledger main he r hd u s n (outside s) := by
  refine ⟨outside_log _,?_,(outside_weight s).le.trans (Nat.zero_le _)⟩
  intro e mem
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
  exact Or.inl ⟨q,rfl⟩

theorem one (h : Descends u v) :
    Ledger main he r hd u (x.X.log (v.solve main he r hd)) v.fuel [child main he r hd v] := by
  refine ⟨List.append_nil _,?_,?_⟩
  · intro e mem
    obtain rfl := List.mem_singleton.mp mem
    exact Or.inr ⟨v,h,rfl⟩
  exact (Nat.add_zero v.fuel).le

theorem append (f : Ledger main he r hd u s m a) (g : Ledger main he r hd u t n b) :
    Ledger main he r hd u (s ++ t) (m+n) (a ++ b) := by
  refine ⟨by rw [List.flatMap_append,f.exactLog,g.exactLog],?_,?_⟩
  · intro e hem
    exact (List.mem_append.mp hem).elim (f.down e) (g.down e)
  rw [Stack.weight,List.map_append,List.sum_append]
  exact Nat.add_le_add f.bound g.bound

theorem batch {I : Type} (l : List I) {event : I → Script} {calls : I → List Call}
    (run : ∀ i, Ledger main he r hd u (event i) n (calls i)) :
    Ledger main he r hd u (l.flatMap event) (l.length*n) (l.flatMap calls) := by
  induction l with
  | nil => exact ⟨rfl,by simp,Nat.zero_le _⟩
  | cons i l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (run i).append ih

end Ledger

end GI.LogSquared.Wide.Wire.RelativeCascade
end
