module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Order
public import Isomorphism.First.Quartic.Ordinary.Elementary.Words
public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Request

@[expose] public section

/-!
# Common context of an active elementary call

The mathematical source records the actual window. Its only machine input
is the common suffix of the two active packets. The nontrivial kernel action
forces a generator, so the degree of the top permutations can be read from
the first permutation in their list.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

structure Source where
  a : Site
  x : Window a
  q : x.Question
  live : Live x q
  active : ¬ q.request.task.topOnly x.F

namespace Source

variable (s : Source)

abbrev task := s.q.request.task
abbrev M := s.task.entry.frame
abbrev N := s.task.leaf.frame

def body := Codec.nat.put s.a.j.measure ++ Jobs.affineData s.task s.x.F

def view : Affine.Descent.View s.N (Jobs.cover s.N) :=
  Layers.Affine.Build.view s.N s.live.nodup

def original : Affine.Descent.View s.M (Jobs.cover s.M) :=
  Layers.Affine.Build.view s.M (s.x.u.single s.a.hd).pairDomain.nodup

theorem generators : s.N.gens ≠ [] := by
  intro he
  apply s.active
  apply (s.task.topOnly_iff s.x.F).mpr
  intro g _
  have hg : g ∈ listGroup s.N.gens := s.N.generated.symm ▸ Subgroup.mem_top g
  rw [he] at hg
  have one : g = 1 := by simpa [listGroup] using hg
  subst g
  exact s.N.action.act_one

end Source

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
