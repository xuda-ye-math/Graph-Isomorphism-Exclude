module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Radical.State
public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# A bounded tape for the two endpoints of the search
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Service GI.Vector.Homogeneous.Split GI.Vector.Homogeneous.Terminal

open GI.RAM.First.Quartic.Inflation.Affine

namespace Problem

variable (p : Problem)

abbrev encode (U : Step.Level p.v) :=
  (Codec.permutation p.v.n).list.put (U.gens.map p.v.act)

def tape (z : p.Frame) := Labels.pair (p.encode z.base) (p.encode z.current)

def room := Atom.Probe.space p.v.n (p.v.n ^ 2)

def bound := 2 * p.room + 1 + p.room

theorem fit (U : Step.Level p.v) : (p.encode U).length ≤ p.room := by
  apply Atom.Probe.list_size
  rw [List.length_map,← p.v.size]
  exact U.short

theorem tape_size (z : p.Frame) : (p.tape z).length ≤ p.bound := by
  rw [tape,Labels.pair_length]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (p.fit z.base)) _)
    (p.fit z.current)

end Problem

structure Input {α : Type} (Γ : Context α) (p : α → Problem) : Prop where
  degree : Num Γ (fun i => (p i).v.n)
  parameter : Num Γ (fun i => (p i).d)
  scale : Num Γ (fun i => GI.LogSquared.CoreRAM.Clock.work (p i).d)
  large : ∀ i, 5 ≤ (p i).d
  roots : PermList Γ (fun i => (p i).s.map (p i).v.act)
  kernel : KernelTest Γ (fun i => (p i).v) (fun i => (p i).π)

variable {α β : Type} {Γ : Context α} {p : α → Problem} {z : ∀ i, (p i).Frame}

namespace Input

variable (h : Input Γ p)

include h

theorem pull {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ k i, Δ.val (r k) i = Γ.val k (e i)) :
    Input Δ (fun i => p (e i)) := by
  refine ⟨h.degree.pull e r he,h.parameter.pull e r he,h.scale.pull e r he,
    fun i => h.large (e i),Word.pull h.roots e r he,?_⟩
  intro γ Θ f t hf g hg
  exact h.kernel (Δ := Θ) (fun j => e (f j)) (fun k => t (r k))
    (fun k j => (hf (r k) j).trans (he k (f j))) g hg

theorem reindex (e : β → α) : Input (Γ.reindex e) (fun i => p (e i)) :=
  h.pull e id (fun _ _ => rfl)

theorem count : Num Γ (fun i => (p i).count) := by
  have a := h.degree.congr (fun i => (p i).v.size.symm)
  have b := (a.mul a).add (Num.const _ 1)
  exact (b.mul b).congr (fun i => by simp only [Problem.count,pow_two])

theorem bound : Num Γ (fun i => (p i).bound) := by
  have r := Atom.Probe.space_num h.degree
    ((h.degree.mul h.degree).congr fun _ => (pow_two _).symm)
  exact (((Num.const _ 2).mul r).add (Num.const _ 1)).add r

theorem top : PermList Γ (fun i => ((p i).v.D.reduce (p i).s).map (p i).v.act) :=
  Atom.Pointwise.reduced (fun i => (p i).v) (fun i => (p i).s) h.degree h.roots

theorem initial : Word Γ (fun i => (p i).tape (p i).initial) :=
  Labels.writePair (PermList.empty (fun i => (p i).v.n)) h.top

end Input

structure Known {α : Type} (Γ : Context α) {p : α → Problem} (z : ∀ i, (p i).Frame) : Prop where
  base : Nonprincipal.Given Γ (fun i => (p i).v) (fun i => (z i).base)
  current : Nonprincipal.Given Γ (fun i => (p i).v) (fun i => (z i).current)

namespace Known

theorem read (hw : Word Γ (fun i => (p i).tape (z i))) : Known Γ (p := p) z := by
  obtain ⟨h₁,h₂⟩ := Labels.readPair (x := fun i => (p i).encode (z i).base)
    (y := fun i => (p i).encode (z i).current) hw
  exact ⟨h₁,h₂⟩

theorem write (h : Known Γ (p := p) z) : Word Γ (fun i => (p i).tape (z i)) :=
  Labels.writePair h.base h.current

theorem reindex (h : Known Γ (p := p) z) (e : β → α) :
    Known (Γ.reindex e) (p := fun i => p (e i)) (fun i => z (e i)) :=
  ⟨h.base.reindex e,h.current.reindex e⟩

end Known

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical
