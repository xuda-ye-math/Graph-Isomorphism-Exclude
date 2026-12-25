module

public import GIReduce.Bound.LogSquared.Hierarchy.Pending
public import GIReduce.Bound.LogSquared.Affine.Walk
public import GIReduce.Bound.Ordinary.Elementary.SectionSource

@[expose] public section

/-!
# Small simple affine leaves on the recorded permutation source
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Equations
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

theorem source : Chief.FromCover q.task.leaf.frame (g.single hd).measure := by
  have he := (g.single hd).degree_le
  change g.degree + 1 + 2 ≤ (g.single hd).measure at he
  exact ⟨g.degree,by omega,g.cover.group,⟨q.task.origin⟩⟩

def Fits (k : ℕ) :=
  q.task.leaf.frame.bits ≤ (d+2+Nat.clog 2 (g.single hd).measure)^k

variable (A : Affine.Irreducible d k) (hs : Fits q k)

def small := A.run q.task.leaf.job (q.task.leaf.size.toEnvelope hs)
  (source q) q.task.leaf.positive q.task.leaf.simple

theorem correct : q.Good (small q A hs).1.answer :=
  ⟨(small q A hs).1.correct,(small q A hs).1.short⟩

theorem charge (ha : Affine.Priced A a b) :
    (small q A hs).2 ≤ LogSquaredBudget a b (g.single hd).measure d :=
  ha q.task.leaf.job (q.task.leaf.size.toEnvelope hs) (source q) q.task.leaf.positive q.task.leaf.simple


end GI.LogSquared.Wide.Equations
end
