module

public import Isomorphism.SingleExponential.Chief.Packets
public import Isomorphism.SingleExponential.Tables.Projected
public import GIReduce.Table.SingleExponential.Projected
public import Isomorphism.First.Quartic.Ordinary.Layers.Compose

@[expose] public section

/-!
# Solving the displayed relative grid at the projected request scale

A cover supplies the visible quotient and the external table port.
The local chart is charged once. Every request, including the repeated
ones, comes from the actual projected dialogue. Its answer is corrected
in the original group.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.RAM.Quartic GI.Bound GI.SingleExponential
open GI.Vector.Homogeneous GI.Faithful.Ordinary.TopPrincipal
open GI.Quartic.OrdinaryRAM.Regular.Layers

namespace Point

variable {d : ℕ} (z : Point d)

abbrev Ask (n : ℕ) := GI.Vector.Homogeneous.Terminal.Call d
  (GI.Vector.Homogeneous.Terminal.Row.Enumeration.publicRates 0)
  n z.M.G (d + Fintype.card z.P)

structure Access (z : Point d) (k : ℕ) where
  f : ∀ w : z.Ask k, w.val.Reply
  script : z.Ask k → Script

structure Projection (z : Point d) where
  n : ℕ
  bound : z.M.Bounds n
  L : Type
  [group : Group L]
  μ : z.M.G →* L
  small : GammaHat d L
  fixed : μ.ker ≤ z.M.action.left.ker
  capacity : ℕ
  price_eq : capacity = area.eval (requestScale d) n
  service : z.Access capacity

attribute [instance] Projection.group

namespace Projection

variable {β : ℕ} [GI.SingleExponential.Cells β] {z : Point d} (x : z.Projection)

abbrev channel : GI.Quartic.TableRAM.Lifted.Channel where
  d := d
  s := Fintype.card z.P
  n := x.capacity
  main := z.main
  hd := z.hd
  G := z.M.G
  L := x.L
  R := Relative.presentation z.M
  t := z.grid
  μ := x.μ
  hg := x.small
  hv := z.visible x.μ x.fixed
  size := (z.measure x.bound).trans_eq x.price_eq.symm
  f := x.service.f
  script := x.service.script

abbrev raw : z.M.Raw := x.channel.task.body.run x.service.f

def query : Query (fun w : z.Ask x.capacity => w.val.Reply) z.M.Raw :=
  .charge (Fourth.fee z.engine z.y) <|
    x.channel.task.body.bind fun a => .done
      (GI.Vector.Affine.Frame.Coordinate.finish z.C.simple z.y a)

abbrev log := (x.query.requests x.service.f).flatMap x.service.script

abbrev answer := Solvable.reply z.u (x.query.run x.service.f)

theorem log_eq : x.channel.log = x.log := by
  simp only [log,query,Query.requests,Query.requests_bind,List.append_nil]

theorem answer_eq : Solvable.reply z.u
    (GI.Vector.Affine.Frame.Coordinate.finish z.C.simple z.y x.raw) = x.answer := by
  simp only [answer,query,Query.run,Query.run_bind]

theorem grid_correct (h : x.channel.sound) :
    z.grid.Good (Fintype.card z.P) x.raw :=
  x.channel.task.valid x.service.f h

theorem correct (h : x.channel.sound) : z.y.Good (x.query.run x.service.f) := by
  simp only [query,Query.run,Query.run_bind]
  exact z.engine.correct z.y z.C.simple _ (x.grid_correct h)

abbrev tablePrices :=
  (GI.Vector.Homogeneous.Terminal.Row.Enumeration.publicRates 0).mixed

def prices : Prices where
  work := localWork.plus (tablePrices.work.substitute area)
  calls := tablePrices.calls.substitute area
  bits := tablePrices.bits.substitute area

private theorem area_eq (d n : ℕ) :
    area.eval (workScale d) n = area.eval (requestScale d) n := by
  rw [area,GI.Vector.Homogeneous.Terminal.Principal.Enumeration.size,Monomial.eval,
    Monomial.eval,pow_zero,pow_zero]

theorem priced :
    Query.Within (fun w => w.val.measure (Relative.presentation z.M)) x.service.f x.query
      (GI.SingleExponential.limits prices d x.n) := by
  have h := GI.SingleExponential.Table.provider_metered z.main 0 z.hd (Relative.presentation z.M)
    x.μ z.grid (Nat.le_add_right _ _) x.small (z.visible x.μ x.fixed) x.channel.size x.service.f
  simp only [Query.Within,query,Query.localCost,Query.localCost_bind,Nat.add_zero,
    Query.requests,Query.requests_bind,List.append_nil]
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ (Monomial.plus_eval _ _ (work_pos d)
      ((by decide : 2 ≤ 16).trans x.bound.large))
    rw [Monomial.substitute_eval,area_eq,← x.price_eq]
    exact Nat.add_le_add (z.fee x.bound) h.1
  · simp only [GI.SingleExponential.limits,prices,Monomial.substitute_eval,← x.price_eq]
    exact h.2.1
  simp only [GI.SingleExponential.limits,prices,Monomial.substitute_eval,← x.price_eq]
  intro w hw
  exact h.2.2 w hw

end Projection
end Point

variable {β : ℕ} [GI.SingleExponential.Cells β]
    {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}

theorem Shown.projected (w : Shown Γ z) (render : Renders)
    (x : ∀ i, (z i).Projection) (sound : ∀ i, (x i).channel.sound)
    (ports : GI.Quartic.TableRAM.Lifted.Ports Γ (fun i => (x i).channel)) :
    Plays Γ (fun i => (x i).log) (fun i => (x i).answer) := by
  have p : Num Γ (fun i => requestScale (d i)) := by
    apply (Cap.capped (Cap.fixed_power w.scale 64) (Cap.square w.degree)).congr
    exact fun i => min_eq_right (request_le_work_pow ((by decide : 2 ≤ 5).trans (z i).hd))
  have t := GI.Quartic.TableRAM.Lifted.runAtRequest (x := fun i => (x i).channel)
    w.degree p (w.coverPacket render) sound ports
  apply (t.congr (fun i => (x i).log_eq) (fun _ => rfl)).finish
  intro γ e hw
  exact ((w.reindex e).finish (fun i => (x (e i)).raw)
    (fun i => (x (e i)).grid_correct (sound (e i))) hw).congr (fun i => (x (e i)).answer_eq)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
