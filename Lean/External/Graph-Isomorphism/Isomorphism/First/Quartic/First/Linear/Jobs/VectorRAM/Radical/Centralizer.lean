module

public import Isomorphism.LogSquared.CoreRAM.Orbit
public import GITheory.Bound.Enumeration.Scale
public import GIMachine.First.Affine.Chart.Locate.Branch.Arithmetic

@[expose] public section

/-!
# Removing only the kernel of the induced action

The normal closures and the lifted marker use the input kernel and roots.
The short invocation bounds the orbit of the lifted marker, preserving
the ordered transversal without traversing the original large orbit.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Service GI.Vector.Homogeneous.Split GI.Vector.Homogeneous.Terminal

namespace Orbit

open GI.RAM.First.Affine.Chart

variable {α : Type} {Γ : Context α} {u : α → Section}

structure Input (Γ : Context α) (u : α → Section) : Prop where
  degree : Num Γ (fun i => (u i).v.n)
  parameter : Num Γ (fun i => (u i).d)
  scale : Num Γ (fun i => GI.LogSquared.CoreRAM.Clock.work (u i).d)
  large : ∀ i, 5 ≤ (u i).d
  roots : PermList Γ (fun i => (u i).s.map (u i).v.act)
  kernel : PermList Γ (fun i => (u i).t.map (u i).v.act)
  seed : Scan.Table Γ (fun i => (u i).v.act (u i).a)

namespace Input

variable (h : Input Γ u)

include h

theorem compare :
    Seed.Matches Γ (fun i => (u i).σ) (fun i => (u i).x) (fun i => (u i).v.act) := by
  intro β Δ e r he g z hg hz
  have hn := h.degree.pull e r he
  have ht : PermList Δ (fun j => (u (e j)).t.map (u (e j)).v.act) :=
    Word.pull h.kernel e r he
  have ha : Scan.Table Δ (fun j => (u (e j)).v.act (u (e j)).a) := Word.pull h.seed e r he
  have left := ((hg.inv hn).mul ha hn).mul hg hn
  have right := ((hz.inv hn).mul ha hn).mul hz hn
  apply (ht.member (left.mul (right.inv hn) hn) hn).congr
  intro j
  apply congrArg bit
  apply propext
  rw [← (u (e j)).compare (g j) (z j)]
  simp only [map_mul,map_inv]

theorem cap (he : timing.mode = .legacy .direct) : Num Γ (fun i => (u i).cap) := by
  have hw := h.scale
  unfold GI.LogSquared.CoreRAM.Clock.work at hw
  rw [he] at hw
  change Num Γ (fun i => GI.Enumeration.workScale (u i).d) at hw
  have k := Locate.Branch.factorial hw h.parameter
  apply ((h.degree.mul h.degree).mul k).congr
  intro i
  rw [min_eq_right (GI.Enumeration.factorial_le_work (u i).d)]
  rw [Section.cap,Atoms.budget,(u i).v.size,pow_two]

theorem given (he : timing.mode = .legacy .direct) : Given Γ (v := fun i => (u i).v) (fun i => (u i).roster) := by
  refine ⟨h.degree,?_,h.compare⟩
  have hrows := Seed.stages (X := fun i => (u i).Y) (fun i => (u i).σ) (fun i => (u i).x)
    (fun i => (u i).v.act) (fun i => (u i).s) h.degree (h.cap he) h.roots
    (fun i => (congrArg List.length (u i).stages_eq).le.trans (u i).bound) h.compare
  exact Word.congr hrows (fun i => congrArg
    (fun l => (Codec.permutation _).list.put (l.map (u i).v.act)) (u i).stages_eq)

theorem run (l : ∀ i, List (u i).v.G) (hl : PermList Γ (fun i => (l i).map (u i).v.act)) :
    PermList Γ (fun i => (Atoms.centralize (u i).v.D (u i).π (u i).onto (u i).s (u i).full
      (u i).t (u i).ker (u i).a (u i).simple (u i).perfect (u i).bounded (l i)).map
      (u i).v.act) := by
  have hv : Visible Γ (fun i => (u i).frame) := ⟨h.degree,h.roots,h.kernel,h.seed⟩
  cases e : timing.mode with
  | legacy m =>
    cases m with
    | direct =>
      exact (hv.adjusted.at_cap (h.cap e) (fun i => (u i).adjusted.bound)).sifted l hl
    | chart main =>
      have hw := h.scale
      unfold GI.LogSquared.CoreRAM.Clock.work at hw
      rw [e] at hw
      exact hv.singleExponential (fun _ => main.aut.order) h.large hw l hl
  | short main =>
    have hw := h.scale
    unfold GI.LogSquared.CoreRAM.Clock.work at hw
    rw [e] at hw
    exact hv.logSquared main hw l hl

end Input
end Orbit

theorem centralizes : Centralizes := by
  intro α Γ v L inst π hπ d s hs t ht a ha hp hg l degree param scale large roots ker seed visible
  let u := fun i => Orbit.Section.mk (v i) (L i) (π i) (hπ i) (d i) (s i) (hs i)
    (t i) (ht i) (a i) (ha i) (hp i) (hg i)
  have h : Orbit.Input Γ u := ⟨degree,param,scale,large,roots,ker,seed⟩
  exact h.run l visible

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical
