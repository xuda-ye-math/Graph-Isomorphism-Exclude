module

public import Isomorphism.LogSquared.FrameRAM.CoverService

@[expose] public section

/-! # Combine complete right-coset answers on the actual subgroup -/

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
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.Position.Batches.Mixed GI.FiniteAlgebra.Dispatch
namespace Covered
variable {v : Node} (K : Subgroup v.H) (l : List v.H) (r : v.H → Option (GeneratorCoset K))

abbrev target (t : v.H) := {g : K | g.val*t ∈ v.solutions}
abbrev back (t : v.H) := Result.shift K.subtype t (r t)
abbrev merge := GeneratorCoset.merge (l.map (back (v := v) K r))

theorem sound (cover : Covers K l) (ok : ∀ t, answers (r t) = target (v := v) K t) :
    answers (merge (v := v) K l r) = v.solutions := by
  have he (t : v.H) : answers (back (v := v) K r t) = v.solutions ∩ RightSet K t := by
    erw [back,Result.shift_exact,ok,target,Result.shifted_hits]
  refine Prefix.union_map l (back (v := v) K r) v.solutions
    (Stack.closed _ v.B.coeff v.v.q.task.commutes _ _) ?_
  intro g
  constructor
  · rintro ⟨u,_,hu⟩
    rw [he] at hu
    exact hu.1
  intro hg
  obtain ⟨t,ht,hg'⟩ := cover g
  exact ⟨t,ht,by rw [he]; exact ⟨hg,hg'⟩⟩

variable {a : α → Node}
theorem solve (D : Data Γ a) (K : ∀ i, Subgroup (a i).H) (l : ∀ i, List (a i).H)
    (rs : PermList Γ (fun i => (l i).map (a i).act)) (cover : ∀ i, Covers (K i) (l i))
    (call : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ t : ∀ i, (a (e i)).H, Scan.Table Δ (fun i => (a (e i)).act (t i)) →
        ∃ q : ∀ i, Option (GeneratorCoset (K (e i))),
        Word Δ (fun i => Solvable.reply ((a (e i)).act.comp (K (e i)).subtype) (q i)) ∧
        ∀ i, answers (q i) = target (v := a (e i)) (K (e i)) (t i)) :
    Solved Γ a := by
  let T := Σ i, (a i).H
  let f := fun z : T => (Codec.permutation (a z.1).degree).put ((a z.1).act z.2)
  let Ω := (Γ.reindex (@Sigma.fst α (fun i => (a i).H))).adjoin f
  have inc : Inclusion Γ Ω Sigma.fst := ⟨some,fun _ _ => rfl⟩
  obtain ⟨s,h,ok⟩ := call inc Sigma.snd (Word.input Ω none)
  let q := fun i (t : (a i).H) => s ⟨i,t⟩
  let m := fun i => (l i).length
  let u := fun z : Σ i, Fin (m i) => (l z.1).get z.2
  have count := Atom.Probe.count (l := l) (f := fun i => ⇑(a i).act) rs
  have items := Atom.Probe.entries (l := l) (f := fun i => ⇑(a i).act) rs D.degree
  refine ⟨fun i => merge (v := a i) (K i) (l i) (q i),?_,
    fun i => sound (v := a i) (K i) (l i) (q i) (cover i) (fun t => ok ⟨i,t⟩)⟩
  refine rowMerge (Γ := Γ) (G := fun i => (a i).H) (X := fun i => (a i).H)
    (fun i => (a i).act) (fun i => PrefixRead.raw (a i).act (a i).faithful)
    l (fun i => back (v := a i) (K i) (q i)) D.degree count ?_
  refine sharedShift (Γ := Γ.bindFin m) (G := fun z => (a z.1).H)
    (H := fun z => ↥(K z.1)) (n := fun z => (a z.1).degree)
    (fun z => (a z.1).act) (fun z => (K z.1).subtype)
    u (fun z => q z.1 (u z)) (D.degree.liftFin m) items ?_
  apply Word.letWord items
  apply h.pull (Δ := (Γ.bindFin m).adjoin (fun z =>
    (Codec.permutation (a z.1).degree).put ((a z.1).act (u z))))
    (fun z => ⟨z.1,u z⟩) (Option.map some)
  rintro (_ | k) z <;> rfl
end Covered

end Node

end GI.LogSquared.FrameRAM
end
