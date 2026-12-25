module

public import Isomorphism.LogSquared.LightRAM.Capacity

@[expose] public section

/-! # One effective capacity for every reachable frame -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.RAM.ShortRead

namespace Job

def envelope (j : Job) :=
  j.B.p + j.N.n + (j.N.m + j.N.n * j.N.n) + j.N.degree + j.B.b +
  (j.N.R.ambient.length + j.B.b * j.B.b) + (j.N.R.actual.length + j.B.b * j.B.b) +
  j.N.n * j.B.k + j.dim * j.B.k

variable {j k : Job}

theorem small (h : j.tracked) (v : (machine Job.packet).Visit j k) :
    k.packet.length ≤ Packet.limit j.envelope := by
  obtain ⟨_,e,hd,hn,hc⟩ := inherited h v
  obtain ⟨ha,hg⟩ := lengths v
  rw [congrArg Local.Setup.b e] at ha hg
  apply Packet.bound
  · rw [e]; unfold envelope; omega
  · exact hn.trans (by unfold envelope; omega)
  · exact hc.trans (by unfold envelope; omega)
  · exact hd.trans (by unfold envelope; omega)
  · rw [e]; unfold envelope; omega
  · exact ha.trans (by unfold envelope; omega)
  · exact hg.trans (by unfold envelope; omega)
  · rw [congrArg Local.Setup.k e]
    exact (Nat.mul_le_mul_right j.B.k hn).trans (by unfold envelope; omega)
  · rw [dimension v,e]; unfold envelope; omega

variable {α : Type} {Γ : Context α} {x : α → Job}

structure Numbers (Γ : Context α) (x : α → Job) : Prop where
  prime : Num Γ (fun i => (x i).B.p)
  field : Num Γ (fun i => (x i).B.k)
  origin : Num Γ (fun i => (x i).dim)
  vector : Num Γ (fun i => (x i).N.n)
  algebra : Num Γ (fun i => (x i).N.m)
  degree : Num Γ (fun i => (x i).N.degree)
  suffix : Num Γ (fun i => (x i).B.b)
  ambient : Num Γ (fun i => (x i).N.R.ambient.length)
  actual : Num Γ (fun i => (x i).N.R.actual.length)

theorem Numbers.space (h : Numbers Γ x) :
    Num Γ (fun i => Packet.limit (x i).envelope + Local.replyWidth (x i).width) :=
  let m := h.algebra.add (h.vector.mul h.vector)
  let d := h.suffix.mul h.suffix
  let tail := h.vector.mul h.field
  let z := ((((((h.prime.add h.vector).add m).add h.degree).add h.suffix).add
    (h.ambient.add d)).add (h.actual.add d)).add tail
  (Packet.limit_num (z.add (h.origin.mul h.field))).add (Local.reply_width (h.degree.add h.suffix))

end Job

theorem solve {α : Type} {Γ : Context α} {x : α → Job} (nums : Job.Numbers Γ x)
    (track : ∀ i, (x i).tracked) (hd : ∀ i, (x i).N.degree = (x i).A.W.D)
    (start : Word Γ (fun i => (x i).packet))
    {n : α → ℕ} (hn : Num Γ n) (budget : ∀ i, (x i).reserve ≤ n i)
    (step : ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
      (∀ j i, Δ.val (k j) i = Γ.val j (e i)) →
      ∀ y : β → Job, (∀ i, (machine Job.packet).Visit (x (e i)) (y i)) →
      Word Δ (fun i => (y i).packet) → Actions Δ y Job.packet) :
    Word Γ (fun i => (x i).answer) :=
  let ready : (machine Job.packet).Handles Γ x := @handles _ Γ Job.packet x (fun {_ _} => step)
  ready.run start hn
    (fun i => ((x i).requests (track i) (hd i)).trans (budget i)) nums.space
    (fun i => fits (track i) (fun _ v => Job.small (track i) v))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
