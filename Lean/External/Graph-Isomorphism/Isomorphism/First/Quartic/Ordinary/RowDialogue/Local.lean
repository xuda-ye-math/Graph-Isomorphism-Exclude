module

public import Isomorphism.First.Quartic.Ordinary.RowDialogue.Budget

@[expose] public section

/-!
# Local instructions of a two-pass dialogue

The first reply is pulled back into the paired state. The second probe
is run on that state. No bound is needed on the reply of an untaken
branch. In the empty case the stored word remains unchanged.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.RAM.Formula GI.Quartic.Large.Replay

variable {A I : Type} {k d M B : ℕ} {D : Dialogue A I} {g : A → I}

structure Round.Correct (r : Round) (D : Dialogue A I) (g : A → I) (k d : ℕ) : Prop where
  probe : ∀ z, r.probe.Runs k d (D.stored z) (D.mark g z)
  pull : ∀ z, r.pull.Runs k d (record (D.response (g z)) (D.stored (some z)))
    (D.stored (D.restore (g z)))

namespace Round

theorem Correct.step {r : Round} (h : r.Correct D g k d) (z : Option A)
    (hm : Capacity d M) (hz : (D.stored z).length ≤ M)
    (hs : ∀ i ∈ Dialogue.log g z, (D.response i).length ≤ M)
    (hb : r.allowance M ≤ B) :
    D.Step g z r.pass k d B ∧ (D.stored (D.next g z)).length ≤ r.allowance M := by
  have hh := r.probe_bound hm hz (h.probe z)
  have hM := r.room M
  have small := hM.trans hb
  have eq (u : A) (hu : z = some u) : (D.response (g u)).length ≤ M :=
    hs (g u) (hu.symm ▸ List.mem_cons_self)
  constructor
  · refine ⟨hz.trans small,fun w => (hh w).mono hb,
      fun u hu => (eq u hu).trans small,?_⟩
    intro u hu w
    subst z
    exact ((r.pull_bound hm (eq u rfl) hz (h.pull u)).1 w).mono hb
  cases z with
  | none => exact hz.trans hM
  | some u => exact (r.pull_bound hm (eq u rfl) hz (h.pull u)).2

end Round

structure Script where
  first : Round
  second : Round
  finish : Code

namespace Script

variable (r : Script)

def allowance (M : ℕ) :=
  let B := r.second.allowance (r.first.allowance M)
  B + r.finish.fee (8*B)

theorem room (M : ℕ) : M ≤ r.allowance M :=
  (r.first.room M).trans ((r.second.room _).trans (Nat.le_add_right _ _))

theorem poly : Poly r.allowance := by
  have h := r.second.poly.comp r.first.poly
  exact h.add (r.finish.poly.comp ((Poly.const _).mul h))

structure Correct (D : Dialogue A I) (k d : ℕ) : Prop where
  left : r.first.Correct D D.first k d
  right : r.second.Correct D D.second k d
  finish : ∀ z, r.finish.Runs k d (D.stored z) (D.final z)

def engine (compare : Block) (a b : ℕ) : Engine :=
  ⟨compare,r.first.pass,r.second.pass,r.finish.program,a,b⟩

variable {r} {N : ℕ}

theorem Correct.prepare (h : r.Correct D k d) (z : Option A)
    (hm : Capacity d M) (hz : (D.stored z).length ≤ M)
    (hs : ∀ i ∈ D.path z, (D.response i).length ≤ M)
    (compare : Block) (a b : ℕ) (hb : r.allowance M ≤ a*N^b) :
    D.Prepared z (r.engine compare a b) k d N := by
  have hM := (r.room M).trans hb
  have hr : r.second.allowance (r.first.allowance M) ≤ a*N^b :=
    (Nat.le_add_right _ _).trans hb
  have hl := (r.second.room _).trans hr
  have hx := r.first.room M
  obtain ⟨left,hv⟩ := h.left.step z hm hz
    (fun i hi => hs i (List.mem_append_left _ hi)) hl
  obtain ⟨right,hu⟩ := h.right.step (D.next D.first z) (hm.mono hx) hv
    (fun i hi => (hs i (List.mem_append_right _ hi)).trans hx) hr
  have ht := hm.mono (hx.trans (r.second.room _))
  have hg := r.finish.mono (ht.direct hu)
  have hf := (h.finish (D.result z)).mono (hg.trans ((Nat.le_add_left _ _).trans hb))
  rw [Dialogue.stored,record_length] at hz
  exact ⟨(show D.root.length ≤ a*N^b by omega),
    (show (D.state z).length ≤ a*N^b by omega),left,right,hf⟩

end Script
end GI.Quartic.OrdinaryRAM.Regular.Comparison

