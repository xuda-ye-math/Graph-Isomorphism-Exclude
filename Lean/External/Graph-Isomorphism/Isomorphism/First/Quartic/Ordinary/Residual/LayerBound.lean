module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Quartic.Ordinary.Residual.Credit
public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Site
public import Isomorphism.First.Quartic.Ordinary.ActiveCharges.Output

@[expose] public section

/-!
# Charging the replay tape to the original invocation

The loop replays only the replies. A bound on the request length would
be circular at this point, since it will be derived from the runtime
of the loop itself. We therefore count frames, bounding each reply on
the actual path, before compiling the layer program.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

set_option exponentiation.threshold 4096

private theorem tape_size {α : Type*} (ask reply : α → Bits)
    (l : List α) (M : ℕ) (hm : ∀ q ∈ l, (reply q).length ≤ M) :
    (tape (l.map fun q => (ask q,reply q))).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => simp [tape]
  | cons q l ih =>
    have hq := hm q List.mem_cons_self
    have ht := ih (fun u hu => hm u (List.mem_cons_of_mem _ hu))
    unfold tape at ht ⊢
    simp only [List.map_cons,List.flatMap_cons,List.length_append,
      List.length_cons,Driver.frame_length]
    rw [Nat.succ_mul l.length]
    omega

set_option maxHeartbeats 600000 in
theorem Regular.Site.log_bound (a : Regular.Site)
    (hf : ∀ z : a.R.Request a.t.rules, z.val.Good (a.f z)) :
    (tape a.source.log).length ≤ a.path.length * (2 * a.y.job.measure ^ 3950 + 1) :=
  tape_size (Regular.visibleFormat.visibleInput a.j.measure)
    (Regular.visibleFormat.visibleOutput a.j.measure a.answer)
    a.path _ (Regular.ActiveCharges.reply a hf)

namespace Invocation

def widePower (s : ℕ) := 1 + (1 + s*8 + 1) + s*4 + s*3950 + 1

private theorem size_bound {N s d F W V L T R : ℕ}
    (hn : 16 ≤ N) (hd : d ≤ N) (hf : F ≤ N) (hw : W ≤ N)
    (hv : V ≤ N ^ (1 + s*8 + 1)) (hl : L ≤ N ^ (s*4))
    (ht : T ≤ L * (2 * R ^ 3950 + 1)) (hr : R ≤ N ^ s) :
    2+d+F+W+V+L+T ≤ N ^ widePower s := by
  let a := 1 + (1 + s*8 + 1) + s*4 + s*3950
  have hpos : 0 < N := by omega
  have ha : N ≤ N ^ a := Nat.le_self_pow (by unfold a; omega) N
  have hV := hv.trans (Nat.pow_le_pow_right hpos
    (show 1 + s*8 + 1 ≤ a by unfold a; omega))
  have hL := hl.trans (Nat.pow_le_pow_right hpos
    (show s*4 ≤ a by unfold a; omega))
  have hR : R ^ 3950 ≤ N ^ (s*3950) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hr _
  have hT : T ≤ 3 * N ^ a := by
    have hp := Nat.one_le_pow (s*3950) N hpos
    have he : 2 * R ^ 3950 + 1 ≤ 3 * N ^ (s*3950) := by omega
    refine (ht.trans (Nat.mul_le_mul hl he)).trans ?_
    rw [Nat.mul_left_comm,← Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (by unfold a; omega))
  have slack := Nat.mul_le_mul_left (N ^ a) hn
  change _ ≤ N ^ (a+1)
  rw [Nat.pow_succ]
  omega

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}

theorem wide_bound (a : Invocation U) (y : Mixed.Ticket a.R e) (hN : a.credit ≤ N) :
    (a.site y).source.wideSize ≤ N ^ widePower (t.domain.param+t.domain.size) := by
  rw [Regular.Site.source_size]
  exact size_bound (a.min_bound hN) (a.degree_bound hN) (a.scale_bound hN)
    (a.work_bound hN) (a.packet_bound y hN) (a.path_bound y hN)
    ((a.site y).log_bound a.hf) (a.ticket_bound y hN)

end Invocation

end GI.Quartic.OrdinaryRAM
