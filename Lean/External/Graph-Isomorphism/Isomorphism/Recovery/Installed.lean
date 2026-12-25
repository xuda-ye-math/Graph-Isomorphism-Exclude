module

public import Isomorphism.Recovery.Clean
public import Isomorphism.SingleExponential.OfCFSG

@[expose] public section

/-!
# Retaining the concrete payload before existential packaging

Use the installed replay, projection and physical auxiliary implementation
of the single-exponential solver. Keeping the payload visible lets the
caller prove zero memory on return from the graph controller.
-/

namespace GI.SingleExponential

open GI.Graph.Rooted GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large
open GI.Quartic.Model.Reduced.Installed (base)
open GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine (procedures solver)

theorem payload_available (h : GI.CFSG) :
    Nonempty (PayloadImplementation (channel 40 le_rfl)) := by
  let main := h.factors
  let aux := installedSolver
  have physical : GI.RAM.Auxiliary.SingleExponential.Physical aux := installedSolver_physical
  let := GI.Vector.Affine.Frame.Chief.shortCells aux
  let c := Frames.chartRules base 0
  have hk : 42 ≤ GI.Enumeration.Table.reserve := by
    unfold GI.Enumeration.Table.reserve
    omega
  let A : Solvers c := fun _ hd => Frames.installed main aux base 0 hd
  let Q : Entry.Replay GI.Enumeration.Table.reserve A := Frames.shortReplay main aux physical
  let D := fun d => (procedures main c.index aux d).solver
  let M := solver main c.index aux (GI.Enumeration.Table.reserve+6) physical
  let P : Projections c := fun d hd => Inflation.projection main hd (D d) 0
  let I := Large.intersectionsOfEntry A Q 0 (Inflation.price c.index 0) P
    (fun _ hd => Frames.installed_correct main aux base 0 hd)
    (fun d hd => Inflation.projection_correct main hd (D d) 0)
    (installed main D M) (fun _ hd => Frames.installed_priced main aux base 0 hd)
    (fun d hd => Inflation.projection_priced main hd (D d) 0) 0
  exact ⟨Table.rooted (Table.payload Table.prices (Table.reduction_correct main)
    (Table.reduction_metered main) (Table.caller hk main) I)⟩

end GI.SingleExponential

namespace GI.Recovery
open GI.SingleExponential GI.Graph.Rooted GI.RAM GI.RAM.Recovery

theorem sweep_bound (k a b n d : ℕ) :
    let t := 2^(a*d) * (n+2)^b
    1 + t + (k*(2*t+2)+1) ≤ 2^(a*d) * (n+2)^(b+Nat.clog 2 (4*k+3)) := by
  let t := 2^(a*d) * (n+2)^b
  have pos : 1 ≤ t := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  refine le_trans ?_ (budget_normalized (4*k+3) a b n d)
  unfold SingleExponentialBudget
  rw [Nat.mul_assoc]
  change 1 + t + (k*(2*t+2)+1) ≤ (4*k+3)*t
  nlinarith [Nat.mul_le_mul_left k pos]

/-- For any fixed number of saved registers, this witness program
can be called repeatedly. The result is in register gap+1 and must be
consumed before the next call. The program never receives the degree. -/
theorem reusable_witness_of_cfsg (h : GI.CFSG) (gap : ℕ) :
    ∃ (p : Program) (a b : ℕ), ∀ n d (G H : SimpleGraph (Fin n)) (r s : Rows n),
      Presents r G → Presents s H → DegreeBound G d → DegreeBound H d →
      ∃ ans, Correct G H ans ∧ ∀ saved : State,
        RunsTo p (First.Restrict.Shift.embed gap saved (State.initial (encodeInput r s)))
          (First.Restrict.Shift.embed gap saved (cleanOutput ((Codec.answer n).put ans)))
          (2^(a*d) * (n+2)^b) := by
  obtain ⟨I⟩ := payload_available h
  let p := SingleExponential.graphProgram I.program
  have basic : ∃ C a b, ∀ n d (G H : SimpleGraph (Fin n)) w,
      DegreeBound G d → DegreeBound H d → GraphEncoding G H w →
      Answers p G H w (SingleExponentialBudget C a b n d) := ⟨_,_,_,linked I⟩
  obtain ⟨C,a,b,solve⟩ := basic
  refine ⟨reusable p (width p) gap,a,b+Nat.clog 2 C+Nat.clog 2 (4*width p+3),?_⟩
  intro n d G H r s hr hs hg hh
  obtain ⟨ans,ok,run⟩ := answers_iff.mp (solve n d G H _ hg hh ⟨r,s,hr,hs,rfl⟩)
  exact ⟨ans,ok,fun saved => (call_reusable I hr hs (run.mono
    (budget_normalized C a b n d)) gap saved).mono (sweep_bound _ _ _ _ _)⟩

end GI.Recovery
