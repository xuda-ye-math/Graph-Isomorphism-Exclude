module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Interface
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Focus

@[expose] public section

/-!
# The hierarchy with two independent degree parameters

Each state uses the caller's presentation at degree `d+s`. The kernel
of the visible action is carried as a proof through the successive
quotient actions. The service and thresholds keep the original `d`.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

namespace Instance

variable (x : Instance)

abbrev hk : x.d ≤ x.d + x.s := Nat.le_add_right _ _
abbrev pos : 1 ≤ x.d + x.s := (by decide : 1 ≤ 5).trans (x.hd.trans x.hk)
abbrev service := Row.Enumeration.service (a := Row.Enumeration.familyExponent) (Row.seed 0) x.hd x.main.aut
abbrev calls := Row.Enumeration.orbitCalls x.service x.R x.t x.hd x.hk x.hg x.hv

variable (b : x.session.Board) (hf : x.μ.ker ≤ b.action.toPerm.ker)

abbrev solve : x.session.Plan :=
  Row.Enumeration.hierarchy x.service x.R x.t x.hd x.hk x.hg
    (Hierarchy.build x.R.gens x.R.generated b.action b.positive b.transitive) b.bounded hf b.cell

variable (h : 2 ≤ b.n)

abbrev task (i j : Fin (b.arity h)) : x.session.Plan :=
  Row.Enumeration.pair x.service x.R x.t x.hd x.hk x.hg (b.parent h)
    b.bounded hf b.cell i (b.primitive h i) j

abbrev stage := Fixed.matrix (x.task b hf h)

abbrev above :=
  Row.Enumeration.hierarchy x.service x.R x.t x.hd x.hk x.hg
    (Hierarchy.build x.R.gens x.R.generated (b.upper h) (b.top h) (b.orbit h))
    ((b.parent h).parent_count.trans b.bounded) (Row.parent_fixed (b.parent h) hf)

theorem step : x.solve b hf = (x.stage b hf h).bind (x.above b hf h) := by
  rcases b with ⟨n,ρ,c,hn,bound,ht,hc,hs⟩
  change 2 ≤ n at h
  match n with
  | 0 => omega
  | 1 => omega
  | n+2 =>
    unfold solve
    rw [Hierarchy.build,Row.Enumeration.hierarchy]

theorem last (e : ¬ 2 ≤ b.n) :
    x.solve b hf = .charge (x.t.measure x.R ^ (rates x.d).operation)
      (.done (b.cell ⟨0,b.positive⟩ ⟨0,b.positive⟩)) := by
  rcases b with ⟨n,ρ,c,hn,bound,ht,hc,hs⟩
  change ¬ 2 ≤ n at e
  obtain rfl : n = 1 := by omega
  unfold solve
  rw [Hierarchy.build,Row.Enumeration.hierarchy]
  rfl

end Instance

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Instance}

structure Data (Γ : Context α) (x : α → Instance) : Prop where
  degree : Num Γ (fun i => (x i).d)
  scale : Num Γ (fun i => GI.Enumeration.workScale (x i).d)
  input : Word Γ (fun i => (x i).session.input)

theorem Data.weaken (h : Data Γ x) {e : β → α} (inc : Inclusion Γ Δ e) :
    Data Δ (fun i => x (e i)) :=
  ⟨h.degree.weaken inc,h.scale.weaken inc,h.input.weaken inc⟩

theorem Data.reindex (h : Data Γ x) (e : β → α) :
    Data (Γ.reindex e) (fun i => x (e i)) :=
  h.weaken ⟨id,fun _ _ => rfl⟩


end GI.Quartic.TableRAM.Lifted
