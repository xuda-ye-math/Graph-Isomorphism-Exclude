module

public import GIReduce.Algebra.Finite.Cost.Report
public import GIReduce.Algebra.Finite.Cost.Bounds.Inputs
public import GIReduce.Algebra.Finite.Cost.Rows.Join

@[expose] public section

/-!
# Local row programs at a subspace split

Both intersections are computed when preparing the lower child.
The two lifts and the window for the affine residual are charged
only when the endpoint transporter is nonempty.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost

open RowProgram

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] {N : Frame.{u,v} p P}
    {h : ℕ} {c : Capacity P} {x : Rows N}

def interiorLimit (b : ℕ) := intersectionUnits b b b + intersectionUnits b b b

def joinLimit (b : ℕ) := joinUnits b b b b b

theorem join_mono {b g t r s u : ℕ} (hg : g ≤ b) (ht : t ≤ b)
    (hr : r ≤ b) (hs : s ≤ b) (hu : u ≤ b) :
    joinUnits g t r s u ≤ joinLimit b := by
  unfold joinLimit joinUnits liftUnits liftKernelUnits requirementUnits windowUnits
    windowProbeUnits intersectionUnits observationUnits
  gcongr

def interiorFee (e : Fits c N h) (a : SmallRows c x) (C : N.Cut)
    (hc : C.rows.length ≤ N.width) : Fee (interiorLimit c.b) :=
  ⟨units (intersection N.coords x.rs C.rows) + units (intersection N.coords x.ts C.rows),by
    apply (Nat.add_le_add (intersection_spec _ _ _).2 (intersection_spec _ _ _).2).trans
    have hr := a.source
    have hs := a.target
    have ht := (le_max_right _ _).trans e.width
    have hu := hc.trans e.width
    unfold interiorLimit intersectionUnits observationUnits
    gcongr⟩

def joinFee (e : Fits c N h) (a : SmallRows c x) (C : N.Cut)
    (hc : C.rows.length ≤ N.width) : Fee (joinLimit c.b) :=
  ⟨joinCost N.coords x.rs x.ts C.rows,
    (residual_data x C).2.trans
      (join_mono ((le_max_left _ _).trans e.width) ((le_max_right _ _).trans e.width)
        a.source a.target (hc.trans e.width))⟩

def plus {a b : ℕ} (f : Fee a) (g : Fee b) : Fee (a+b) :=
  ⟨f.val+g.val,Nat.add_le_add f.property g.property⟩

def splitLimit (b : ℕ) := interiorLimit b + joinLimit b

end GI.FiniteAlgebra.Dispatch.Cost
