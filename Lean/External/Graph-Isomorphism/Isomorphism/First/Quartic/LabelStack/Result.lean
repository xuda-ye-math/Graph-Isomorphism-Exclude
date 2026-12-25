module

public import Isomorphism.First.Quartic.LabelStack.GroupVisit
public import Isomorphism.First.Quartic.LabelStack.RefineVisit
public import Isomorphism.First.Quartic.Terminal.Result

@[expose] public section

/-!
# Execution of the sparse labelled scheme

The same finite instruction set works for every scheme depth. The
profile prefix bounds the size of every descendant profile. The unary
allowance bounds the active count, expansion and initial row volumes.
The compactness invariant bounds all intermediate answer words.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack

open GI.RAM GI.RAM.First.Labels GI.RAM.First.Quartic
open GI.RAM.First.Quartic.LabelStack GI.RAM.First.Quartic.Restriction
open GI.Tables GI.Tables.Label GI.Faithful

theorem covers (D : Domain) {M K : Subgroup D.H} {a b n W : ℕ}
    {ρ : RightAction D.H (Fin a)} {σ : RightAction D.H (Fin b)}
    (P : Layer ρ σ) (A : Scheme D.H M K)
    (listed : Fixed.Quartic.ListedLayer P D.B.d)
    (native : LabelScheme.Native P A) (bounded : A.BoundedBy D.B.d W) :
    Covers D (Codec.nat.put W ++ shared D.S.base P) n A := by
  induction A with
  | point p =>
    rw [LabelScheme.Native] at native
    rw [Scheme.BoundedBy] at bounded
    obtain ⟨x,fix,detect,h⟩ := native
    subst p
    exact Covers.point D _ bounded listed
  | group name le low high il ih =>
    rw [LabelScheme.Native] at native
    rw [Scheme.BoundedBy] at bounded
    exact Covers.group D name le low high (il native.1 bounded.2.1) (ih native.2 bounded.2.2)
  | refine e child ih =>
    rw [LabelScheme.Native] at native
    rw [Scheme.BoundedBy] at bounded
    exact Covers.refine D e child (ih native bounded.2.2.2)

namespace Problem

theorem trace (z : Problem) (n : ℕ) (hb : z.D.B.N ≤ n) (hx : (start z.input).length ≤ n) :
    Trace (steps z.D.B) (GI.RAM.First.Quartic.LabelStack.width n)
      (start z.input) z.output z.log (n^41) := by
  have hi : z.input.length ≤ n := by rw [start,List.length_cons,List.length_cons] at hx; omega
  unfold input envelope at hi
  obtain ⟨hh,h⟩ := pair_parts hi
  have ha := (pair_parts h).1
  have hw : z.W ≤ n := by
    have h' := (pair_parts hh).2
    rw [List.length_append,Codec.nat_length] at h'
    omega
  have hl := z.hl.trans hw
  have hr := z.hr.trans hw
  have he := z.fits.bounds.2.2.1
  have cert := covers z.D z.P z.scheme z.listed z.native z.bounded hb hh ha z.L z.B z.c
    ((Nat.mul_le_mul_left _ he).trans hl) ((Nat.mul_le_mul_left _ he).trans hr) z.small
  exact cert.raise (total_cost z.L z.B (z.D.B.two.trans hb) z.fits (z.ha.trans hw) (z.hb.trans hw)
    hl hr)

theorem run : Executes := by
  have h := Effective.run (E := steps) (B := fun z : Problem => z.D.B)
    (x := fun z => start z.input) (y := output) (l := log)
    (effective Terminal.TerminalInput.run) width_poly (First.Stage.power Formula.Poly.input 41) trace
  apply h.after
  intro α Γ f hx
  exact (Formula.Word.const _ [false,false]).append hx

end Problem

end GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack
