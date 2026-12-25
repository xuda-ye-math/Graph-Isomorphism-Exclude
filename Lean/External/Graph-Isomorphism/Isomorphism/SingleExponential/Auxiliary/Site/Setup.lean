module

public import Isomorphism.SingleExponential.Auxiliary.Site.Receive

@[expose] public section

/-!
# Reading the normalization outcome

A trivial group and an entirely scalar group both use the specified
identity test. In the other case read the narrow partition and keep
the three-part partition for later comparisons.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open Adaptive TreeWire

structure Partition (w : Site) where
  positive : 0 < w.j.charged.degree
  k : ℕ
  d : Forest.Display w.x (Fin k)
  small : ∀ i, 12 * d.parts.n i ≤ w.j.charged.degree
  three : Forest.Display w.x (Fin 3)
  lo : ∀ i, w.j.charged.degree ≤ 4 * three.parts.n i
  hi : ∀ i, 2 * three.parts.n i ≤ w.j.charged.degree

namespace Partition

variable {w : Site} (b : w.Partition)

abbrev normal := Forest.Displayed.product b.positive b.k b.d b.small b.three b.lo b.hi

theorem of_parts (d : Forest.Displayed w.x) (hp : DomainWire.hasParts d) :
    ∃ a : w.Partition, d = a.normal := by
  cases d with
  | trivial => contradiction
  | product h k e hs t hl hu => exact ⟨⟨h,k,e,hs,t,hl,hu⟩,rfl⟩

theorem no_parts (d : Forest.Displayed w.x) (hp : ¬ DomainWire.hasParts d) :
    ∃ e : Subsingleton w.x.K, d = Forest.Displayed.trivial e := by
  cases d with
  | trivial e => exact ⟨e,rfl⟩
  | product => exact (hp True.intro).elim

abbrev active := Model.active w.localPair b.d.parts

def path (j : Fin b.k) (hj : b.active = some j) : w.Route :=
  ⟨b.positive,b.k,b.d,Model.select w.localPair w.x.localList w.x.local_top b.d.parts
    b.small w.source j (Model.nonscalar _ _ hj)⟩

theorem path_eq (j : Fin b.k) (hj : b.active = some j) :
    w.route b.normal = .inr (b.path j hj) := by
  unfold route normal
  dsimp only
  split
  · next e => exact absurd (hj.symm.trans e) (by simp)
  next _ e =>
    obtain rfl := Option.some.inj (hj.symm.trans e)
    rfl

theorem inactive_eq (hj : b.active = none) :
    w.route b.normal = .inl (w.constant (Model.inactive _ _ hj)) := by
  unfold route normal
  dsimp only
  split
  · rfl
  next _ e => exact absurd (hj.symm.trans e) (by simp)

end Partition

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}

namespace Visible

variable (h : Visible Γ w)
include h

theorem translate :
    Word Γ (fun i => Adaptive.translate (w i).node) := by
  have hs : PermList Γ (fun i => (w i).x.l.map (w i).j.u) := by
    apply Word.congr h.labels
    intro i
    dsimp only
    symm
    erw [← (w i).x.local_map,List.map_map]
    rfl
  exact (Word.bit _ true).append (Word.append hs h.tail)

theorem fixed (constant : ∀ i g, g ∈ (w i).localPair.solutions (w i).source (w i).target ↔
    1 ∈ (w i).localPair.solutions (w i).source (w i).target) :
    Word Γ (fun i => (w i).verdict ((w i).fixed (constant i)
      (w i).identityTest (w i).identityTest_iff)) := by
  apply (Word.iteEq h.identity (Num.const _ 1) (Replay.tag 0 h.translate)
    (Word.const _ (Codec.nat.put 0 ++ [false]))).congr
  intro i
  simp only [bit_eq,Site.fixed]
  split <;> rfl

theorem trivial (e : ∀ i, Subsingleton (w i).x.K) :
    Word Γ (fun i => (w i).verdict ((w i).trivial (e i))) :=
  h.fixed (fun i g => by rw [(e i).elim g 1])

theorem constant (e : ∀ i, scalars (w i).localPair.D.action = ⊤) :
    Word Γ (fun i => (w i).verdict ((w i).constant (e i))) :=
  h.fixed (fun i => scalar_test (w i).localPair (e i) (w i).source (w i).target)

theorem path (b : ∀ i, (w i).Partition) (a : DomainWire.Listed Γ (fun i => (b i).d))
    (j : ∀ i, Fin (b i).k) (hj : ∀ i, (b i).active = some (j i)) :
    Route.Visible Γ w (fun i => (b i).path (j i) (hj i)) := by
  have hr := h.selected a (fun i => (b i).small) j (h.active a j hj)
    (fun i => Model.nonscalar _ _ (hj i))
  exact ⟨h,show_union h a hr,show_union h a (complement (DomainWire.Listed.count a) hr)⟩

end Visible

end GI.RAM.Auxiliary.SingleExponential.Double.Site
