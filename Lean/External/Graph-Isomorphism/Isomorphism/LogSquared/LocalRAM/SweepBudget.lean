module

public import Isomorphism.LogSquared.LocalRAM.SweepJob

@[expose] public section

/-! # Bounding storage and replaying the walk in radius order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

section
variable {A : Type} (trace piece : ℕ → List A)

theorem trace_steps (init : trace 0 = []) (step : ∀ i, trace (i+1) = trace i ++ piece i)
    (n : ℕ) : (List.finRange n).flatMap (fun j => piece j.val) = trace n := by
  induction n with
  | zero => simp [init]
  | succ n ih =>
    rw [List.finRange_succ_last, step, ← ih]
    simp [List.flatMap_append, List.flatMap_map]

end

namespace Job

variable (w : Job)

def budget :=
  w.t.width^3 + 1 + w.t.width^3 * Payload.permBound w.m + Payload.permBound w.m + 1

variable (i : Fin w.k) (c : Fin w.n → Bool) (u : ℕ)

theorem storage : (w.state i c u).length ≤ w.budget := by
  rw [state]
  cases e : w.value i c u with
  | none => exact Nat.succ_le_succ (Nat.zero_le _)
  | some z =>
    have h := w.R.walk_width i c u w.fee w.x.f z e
    let l := z.generators.map (w.action i)
    have hl : l.length ≤ w.t.width^3 := (List.length_map _).le.trans h
    have hw := (Codec.permutation w.m).list_length_le l (Payload.permBound w.m)
      (fun σ _ => Codec.permutation_length_le σ)
    change (true :: ((Codec.permutation w.m).list.put l ++
      (Codec.permutation w.m).put (w.action i z.rep))).length ≤ _
    rw [List.length_cons,List.length_append]
    exact Nat.succ_le_succ (Nat.add_le_add
      (hw.trans (Nat.add_le_add (Nat.succ_le_succ hl) (Nat.mul_le_mul_right _ hl)))
      (Codec.permutation_length_le _))

theorem trace :
    (List.finRange u).flatMap (fun j => w.x.log (w.turn i c j.val)) =
      w.x.log (w.R.walk i c w.fee u) := by
  apply trace_steps (fun v => w.x.log (w.R.walk i c w.fee v))
    (fun v => w.x.log (w.turn i c v)) rfl
  intro v
  rw [Route.walk,Port.log_bind]

theorem advance :
    Solvable.reply (w.action i) (w.x.output (w.turn i c u)) = w.state i c (u+1) := by
  simp only [state,value,Port.output,Route.walk,Query.run_bind,turn]

end Job

variable {α : Type} {Γ : Formula.Context α} {w : α → Job}
    {i : ∀ b, Fin (w b).k} {c : ∀ b, Fin (w b).n → Bool}

namespace Known

variable (h : Known Γ w)
include h

theorem budget : Num Γ (fun b => (w b).budget) := by
  have hm := h.data.degree
  have ht := h.data.width
  have one := Num.const Γ 1
  have p := (hm.add one).add (hm.mul (hm.add one))
  have u : Num Γ (fun b => (w b).t.width^3) :=
    ((ht.mul ht).mul ht).congr (fun _ => by rw [pow_succ,sq])
  exact (((u.add one).add (u.mul p)).add p).add one

theorem initial (hi : Num Γ (fun b => (i b).val)) :
    Word Γ (fun b => (w b).state (i b) (c b) 0) := by
  have hl := h.data.subgroupGens i hi
  have hg : Scan.Table Γ (fun b => (w b).action (i b) 1) :=
    (Scan.Table.identity h.data.degree).congr (fun _ =>
      congrArg (Codec.permutation _).put (map_one _).symm)
  exact (Word.bit Γ true).append (Word.append hl hg)

end Known

end GI.LogSquared.Wide.Wire.Sweep
end
