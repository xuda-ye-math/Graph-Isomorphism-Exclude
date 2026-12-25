module

public import Isomorphism.LogSquared.RelativeRAM.Tuple.Report

@[expose] public section

/-! # All four classifier branches have the required ordered outputs -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeTuplePlay
open GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual MatchPlay RelativeCosetPlay
open _root_.CFSG.Open GI.Simple.ClassicalBridge
variable {n B E r k : ℕ} (a : Deck) (τ : RightAction a.G (Fin n)) (i : Fin n)

open GI.LogSquared.Polar

theorem project_report {u : Format} (p : PolarData u k) (H : Polar.Model p.K)
    (hc : Checked a.rows p.table) (hm : 9 ≤ k)
    (hw : (Nat.card u.K ^ k)^2 ≤ B) (hn : B < n) (hr : 40008 ≤ r) (he : n^r ≤ E) :
    PolarReport a τ i
      (Star.Residual.project p.K u.table p.index (destination a) τ i H p.table hc hm hw hn hr he)
      r p :=
  ⟨p.table.result_some hc a.all,polar_matches a τ i u p H hc _ hm hw hn hr he⟩

set_option maxHeartbeats 700000 in
theorem classified {d : ℕ} {b : Parameter} (u : Format) (t : Models.Tag u.K b.m)
    (hb : Fits a.rows.length b) (hf : Nat.card u.K = b.p ^ b.a)
    (ht : Eligible b t) (hc : Certified a.rows u.table b t)
    (hs : Sizes a.G u.K b.m) (hd : EmbedsSym d a.G) (hw : d^32 ≤ B) (hn : B < n)
    (hr : 40008 ≤ r) (he : n^r ≤ E) :
    Report a τ i (classify (destination a) τ i u.table t hb hf ht hc hs hd hw hn hr he)
      r u b.m (b.p^(b.a/2)) t := by
  have hm := hs.dimension
  have hv : (Nat.card u.K ^ b.m)^2 ≤ B :=
    (Nat.pow_le_pow_left (hs.vectors hd) 2).trans ((pow_mul d 16 2).ge.trans hw)
  cases t with
  | sl =>
    exact ⟨(special u.table b.m).result_some hc a.all,special_matches a τ i u hc _ hv hn hr he⟩
  | sp =>
    change b.m = 2*(b.m/2) at ht
    have heq : b.m/2+b.m/2 = b.m := by omega
    exact project_report a τ i (alternating u (b.m/2)) symplectic_model hc (by omega)
      (by rwa [heq]) hn hr he
  | su =>
    change b.a = (b.a/2)*2 at ht
    have ha := hb.2.2.1
    exact project_report a τ i (hermitian u b.m (b.p^(b.a/2)))
      (frobenius_model (by omega) hb.2.1 (by omega) (by rw [← pow_mul,← ht,hf]))
      hc (by omega) hv hn hr he
  | quad A =>
    exact project_report a τ i (RelativeTuplePlay.quadratic u A) (quadratic_model A ht (by omega))
      hc (by omega) hv hn hr he

end GI.LogSquared.Wide.Wire.RelativeTuplePlay
end
