module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Price
public import Isomorphism.First.Quartic.First.Linear.Jobs.Join.Scale
public import Isomorphism.First.Quartic.Ordinary.RowDialogue.Price

@[expose] public section

/-!
# One input bound for all auxiliary packets

Each auxiliary job already carries the reachability evidence for its
local scale. This differs from reachability in a particular execution.
Consequently we can bound the word even when that execution never
requests it. The three summands account for vector, chart, and
attachment packets, respectively.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.Visible.Limits

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U)

open Regular.Comparison (power_poly)

def input (u v n : ℕ) :=
  Jobs.Transport.Fits.packet (n^u) + ChartRAM.Fits.packet ((n^v)^8) + Join.Query.packet (n^u)

theorem input_poly (u v : ℕ) : Poly (input u v) :=
  ((Jobs.Transport.Fits.packet_poly.comp (power_poly u)).add
    (ChartRAM.Fits.packet_poly.comp ((power_poly 8).comp (power_poly v)))).add
    (Join.Query.packet_poly.comp (power_poly u))

private theorem vector {u v : ℕ} {q : Jobs.Transport.Query}
    (h : Jobs.Transport.Fits q (N^u)) : q.word.length ≤ input u v N :=
  h.length.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

private theorem chart {u v : ℕ} {q : ChartRAM.Query}
    (h : ChartRAM.Fits q ((N^v)^8)) : q.word.length ≤ input u v N :=
  h.length.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

variable {j : Internal d} {R : Frame j}

def Admits (bound : ℕ) (z : (extraJobs R t e hd k).Job) := (packetAt z).word.length ≤ bound

theorem admits {bound : ℕ} (z : (extraJobs R t e hd k).Job) {w : Bits}
    (eq : (packetAt z).word = w) (h : w.length ≤ bound) : Admits bound z :=
  (congrArg List.length eq).le.trans h

theorem word_bound (hn : a.credit ≤ N) (z : a.X.Job) :
    Admits (input (vectorPower t e) (ChartRAM.chartPower t) N) z := by
  rcases z with (⟨⟨u,F,he,scope,x,hx,w⟩,path⟩|y)|(y|y)
  · let L : First a.R t hd k := ⟨u,F,he,scope,x,hx⟩
    cases w with
    | compare i s r =>
      exact admits _ (comparison_word L i s r path) (vector (comparison_fits a hn L i s r path))
    | probe i => exact admits _ (probe_word L i path) (vector (probe_fits a hn L i path))
    | preliminary b y hy =>
      exact admits _ (ChartRAM.principal_word L b y hy path)
        (chart (ChartRAM.principal_fits a hn L b y hy))
  · exact admits _ (ChartRAM.orbit_word y) (chart (ChartRAM.orbit_fits a hn y))
  · exact admits _ (recursive_word y) (vector (recursive_fits a hn y))
  exact admits _ (Join.Query.word_eq y)
    ((Join.Query.size (q := Join.Query.ofAttachment y) (Join.Query.fits a hn y)).trans
      (Nat.le_add_left _ _))

end GI.Quartic.Large.Linear.Jobs.Visible.Limits
