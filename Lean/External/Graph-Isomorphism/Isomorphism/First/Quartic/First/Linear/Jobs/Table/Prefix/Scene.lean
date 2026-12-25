module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Dispatch
public import Isomorphism.First.Caller.Adjusted.Program
public import Isomorphism.First.Caller.Primitive.Dialogue

@[expose] public section

/-!
# Physical data for the primitive service

The price parameter and the automorphism estimate select the same
service as the enclosing matching routine. The input consists of the
original numbered table and the transported block, together with the
two common degree registers. The acting group is used only to specify
their interpretation.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Graph.FirstPlans.Frame.Layers (adjustInput adjustOutput backInput backOutput)

structure Scene (r : Rates) (a : ℕ) where
  d : ℕ
  s : ℕ
  G : Type
  [group : Group G]
  R : Numbered d s G
  t : Tables.Input G
  hd : 5 ≤ d
  aut : Simple.ExceptionalAut.{0} d a
  y : Residual R t 10
  valid : y.Valid
  f : Replies R (Prefix.finalRates r a) t
  script : (Prefix.finalRates r a).Request R t → Script

attribute [instance] Scene.group

variable {r : Rates} {a : ℕ}

namespace Scene

variable (z : Scene r a)

abbrev x : Session := ⟨z.d,z.s,z.G,z.R,z.t,Prefix.finalRates r a,z.f,z.script⟩

abbrev raw := adjustInput z.y
abbrev adjusted := adjustOutput z.y
abbrev base := z.y.scope.base
abbrev task := Fixed.task z.y
abbrev image := z.task.image
abbrev degree := z.y.degree
abbrev act := z.y.action
abbrev grid := z.y.restricted
abbrev carrier := z.y.acting
abbrev engine := Prefix.engine r z.hd z.aut
abbrev merge := Prefix.merge r z.hd z.aut
abbrev factor := (z.engine.first.choose z.image).1
abbrev solve := (Prefix.service r z.hd z.aut).expand z.R z.t z.y

abbrev Command := z.x.Program (Answer z.carrier)
abbrev response (p : z.Command) := ShortRead.Pullback.reply z.base.action (p.run z.f)

abbrev choose : z.Command :=
  Graph.FirstPlans.Frame.Layers.Primitive.choose z.engine z.hd z.aut z.merge z.y z.factor

abbrev affine (h : IsMulCommutative z.factor.U) : z.Command :=
  Graph.FirstPlans.Frame.Layers.Primitive.affine z.engine z.hd z.aut z.merge z.y z.factor h

abbrev direct (h : ¬ IsMulCommutative z.factor.U) : z.Command :=
  Graph.FirstPlans.Frame.Layers.Primitive.direct z.merge z.y z.factor a h

theorem requests : z.choose.requests z.f = z.solve.requests z.f :=
  Graph.FirstPlans.Frame.Layers.Primitive.choose_requests _ _ _ _ _ _ _

theorem restored : z.x.result z.solve = backOutput z.y (z.choose.run z.f) := by
  have ans : z.y.restore (z.choose.run z.f) = z.solve.run z.f :=
    Graph.FirstPlans.Frame.Layers.Primitive.choose_run _ _ _ _ _ _ _
  rw [backOutput,ans]
  rfl

theorem yes (h : IsMulCommutative z.factor.U) : z.choose = z.affine h := by
  rw [choose,Graph.FirstPlans.Frame.Layers.Primitive.choose,dite_eq_left h]

theorem no (h : ¬ IsMulCommutative z.factor.U) : z.choose = z.direct h := by
  rw [choose,Graph.FirstPlans.Frame.Layers.Primitive.choose,dite_eq_right h]

end Scene

variable {α β : Type} {Γ : Context α} {z : α → Scene r a}

structure Visible (Γ : Context α) (z : α → Scene r a) : Prop
    extends Header Γ (fun i => (z i).x) where
  raw : Word Γ (fun i => (z i).raw)

theorem Visible.weaken (h : Visible Γ z) {Δ : Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Visible Δ (fun i => z (e i)) :=
  ⟨h.toHeader.weaken inc,h.raw.weaken inc⟩

theorem Visible.reindex (h : Visible Γ z) (e : β → α) :
    Visible (Γ.reindex e) (fun i => z (e i)) := h.weaken ⟨id,fun _ _ => rfl⟩

abbrev Live (Γ : Context α) (z : α → Scene r a) (p : ∀ i, (z i).Command) : Prop :=
  Available Γ (fun i => (z i).x) (fun i => (z i).x.used (p i))

abbrev Runs (Γ : Context α) (z : α → Scene r a) (p : ∀ i, (z i).Command) : Prop :=
  Plays Γ (fun i => (z i).x.visible (p i)) (fun i => (z i).response (p i))

end GI.Quartic.TableRAM.Primitive

