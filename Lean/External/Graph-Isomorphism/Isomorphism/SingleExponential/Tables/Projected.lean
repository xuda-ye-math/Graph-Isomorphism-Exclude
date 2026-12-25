module

public import Isomorphism.SingleExponential.Tables.Installation
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Transfer
public import GITheory.Bound.SingleExponential.Scale

@[expose] public section

/-!
# Execution of a projected table with its original denominator

The physical reply is decoded before the next question. Both the inner
and the ambient channel preserve their complete ordered dialogues.
The only scale computed by the table traversal is P.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.SingleExponential

def instanceAtRequest (x : Instance) : SingleExponential.Instance where
  d := x.d
  s := x.s
  main := x.main
  hd := x.hd
  G := x.G
  L := x.L
  k := x.d + x.s
  hk := Nat.le_add_right _ _
  R := x.R
  t := x.t
  μ := x.μ
  hg := x.hg
  hv := x.hv
  f := x.f
  script := x.script

variable {α : Type} {Γ : Context α} {x : α → Channel}

theorem runAtRequest (degree : Num Γ (fun i => (x i).d))
    (scale : Num Γ (fun i => GI.SingleExponential.requestScale (x i).d))
    (input : Word Γ (fun i => ((x i).t.packet (x i).R).encode))
    (sound : ∀ i, (x i).sound) (port : Ports Γ x) :
    Plays Γ (fun i => (x i).log) (fun i => (x i).answer) := by
  have size := (read (x := fun i => (x i).inner.session) input).1.degree
  exact (SingleExponential.computes (fun i => instanceAtRequest (x i).inner)
    degree (degree.add size) scale input
    (fun i => (x i).valid (sound i)) (handles sound port)).congr
      (fun i => (x i).log_eq.symm) (fun i => (x i).answer_eq.symm)

namespace Link

variable {x : α → Link}

theorem runAtRequest (degree : Num Γ (fun i => (x i).d))
    (scale : Num Γ (fun i => GI.SingleExponential.requestScale (x i).d))
    (input : Word Γ (fun i => ((x i).t.packet (x i).R).encode))
    (gens : PermList Γ (fun i => (x i).T.gens.map (x i).T.action))
    (sound : ∀ i, (x i).sound) (outside : Ports Γ x) :
    Plays Γ (fun i => (x i).log) (fun i => (x i).answer) :=
  (Lifted.runAtRequest (x := fun i => (x i).inner) degree scale input
    (fun i => (x i).valid (sound i)) (ports gens sound outside)).congr
      (fun i => (x i).log_eq.symm) (fun i => (x i).answer_eq.symm)

theorem runAtWork (degree : Num Γ (fun i => (x i).d))
    (scale : Num Γ (fun i => GI.SingleExponential.workScale (x i).d))
    (input : Word Γ (fun i => ((x i).t.packet (x i).R).encode))
    (gens : PermList Γ (fun i => (x i).T.gens.map (x i).T.action))
    (sound : ∀ i, (x i).sound) (outside : Ports Γ x) :
    Plays Γ (fun i => (x i).log) (fun i => (x i).answer) := by
  have price : Num Γ (fun i => GI.SingleExponential.requestScale (x i).d) := by
    apply (Cap.capped (Cap.fixed_power scale 64) (Cap.square degree)).congr
    intro i
    exact min_eq_right (request_le_work_pow ((by decide : 2 ≤ 5).trans (x i).hd))
  exact runAtRequest degree price input gens sound outside

end Link
end GI.Quartic.TableRAM.Lifted
