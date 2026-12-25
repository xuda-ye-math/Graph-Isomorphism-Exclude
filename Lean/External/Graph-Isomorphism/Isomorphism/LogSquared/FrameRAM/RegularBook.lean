module

public import Isomorphism.LogSquared.FrameRAM.RegularLetters

@[expose] public section

/-! # Check both variances of every mark, including repeated and empty rows -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.LogSquared.Positions
namespace Letters

variable {a : α → Node} {s : ∀ i, CoverTable (a i).v.P.I}
    {d : ∀ i, Letters (a i) (s i)}

structure Checks (Γ : Formula.Context α) {a : α → Node}
    {s : ∀ i, CoverTable (a i).v.P.I} (d : ∀ i, Letters (a i) (s i)) : Prop where
  primal : Lengths Γ s (fun i => (d i).vec)
  dual : Lengths Γ s (fun i => (d i).dual)
  vector : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, (a (e i)).H, Scan.Table Δ (fun i => (a (e i)).act (g i)) →
    ∀ v : ∀ i, (a (e i)).axes.Vectors, Num Δ (fun i => Roster.rank (s (e i)) (v i).1) →
      Num Δ (fun i => Roster.rank ((d (e i)).vec (v i).1) (v i).2) →
      Num Δ (fun i => bit (g i ∈ (a (e i)).axes.atVector (v i)))
  form : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, (a (e i)).H, Scan.Table Δ (fun i => (a (e i)).act (g i)) →
    ∀ v : ∀ i, (a (e i)).axes.Forms, Num Δ (fun i => Roster.rank (s (e i)) (v i).1) →
      Num Δ (fun i => Roster.rank ((d (e i)).dual (v i).1) (v i).2) →
      Num Δ (fun i => bit (g i ∈ (a (e i)).axes.atForm (v i)))

theorem Checks.read (h : Checks Γ d) : Book.Read Γ (fun i => (d i).book) := by
  refine ⟨h.primal.total,h.dual.total,?_,?_,?_⟩
  · intro β Δ e inc x hx
    exact ((h.primal.pull inc).split x hx).1
  · intro β Δ e inc x hx
    exact ((h.dual.pull inc).split x hx).1
  intro β Δ e inc m g hm hg
  obtain ⟨v,w⟩ := Roster.halves (v := fun i => (d (e i)).book.vec)
    (f := fun i => (d (e i)).book.dual) (x := m) hm
  have p := Roster.listAll (v := fun i => (d (e i)).book.vec) (fun i => (m i).1)
    (fun i x => g i ∈ (a (e i)).axes.atVector x) v (by
      intro γ Ω u k y hy
      have c : Inclusion Γ Ω (e ∘ u) :=
        ⟨k.port ∘ inc.port,fun z i => (k.value (inc.port z) i).trans (inc.value z (u i))⟩
      obtain ⟨r,b⟩ := (h.primal.pull c).split y hy
      exact h.vector c (fun i => g (u i)) (Word.weaken hg k) y r b)
  have q := Roster.listAll (v := fun i => (d (e i)).book.dual) (fun i => (m i).2)
    (fun i x => g i ∈ (a (e i)).axes.atForm x) w (by
      intro γ Ω u k y hy
      have c : Inclusion Γ Ω (e ∘ u) :=
        ⟨k.port ∘ inc.port,fun z i => (k.value (inc.port z) i).trans (inc.value z (u i))⟩
      obtain ⟨r,b⟩ := (h.dual.pull c).split y hy
      exact h.form c (fun i => g (u i)) (Word.weaken hg k) y r b)
  apply (bit_and p q).congr
  intro i
  rw [Named.row_eq,Subgroup.mem_inf,GI.LogSquared.Positions.Tests.mem,
    GI.LogSquared.Positions.Tests.mem]

end Letters

end Node

end GI.LogSquared.FrameRAM
end
