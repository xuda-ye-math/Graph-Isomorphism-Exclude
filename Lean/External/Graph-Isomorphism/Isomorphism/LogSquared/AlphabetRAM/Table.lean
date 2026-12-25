module

public import Isomorphism.LogSquared.AlphabetRAM.Arrow

@[expose] public section

/-! # Uniform polynomial output of the natural letter bijection -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.Alphabet
open GI.LogSquared.QuotientChief
open GI.LogSquared.Wide.Wire.CoordinatePlay (large)
open GI.Tables.Fixed.Recognition
open GI.RAM.First.Affine.Chart
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m k : ℕ} (c : Cover (Fin m))


open GI.RAM.Quartic.Aligned.Common

def table {p q : ℕ} (f : Fin p ≃ Fin q) :=
  Codec.nat.put p ++ fields (List.ofFn (fun i => Codec.nat.put (f i).val))

variable {α β : Type} {Γ : Context α} {Δ : Context β} {n q : α → ℕ}
    {u : ∀ i, Cover (Fin (n i))} {v : ∀ i, Cover (Fin (q i))}

theorem writePerm {r l : α → ℕ} (f : ∀ i, Fin (r i) ≃ Fin (l i))
    (count : Num Γ r)
    (each : Num (Γ.bindFin r) (fun z => (f z.1 z.2).val)) :
    Word Γ (fun i => table (f i)) :=
  count.put.append (Fields.tabulate (n := r)
    (f := fun i j => Codec.nat.put (f i j).val) count each.put)

theorem putTable (a : ∀ i, Arrow (u i) (v i))
    (h : Word Γ (fun i => (a i).F.input)) (s : ∀ i, large (u i).denote) :
    Word Γ (fun i => table ((a i).move (s i))) := by
  refine writePerm (fun i => (a i).move (s i)) ?_ ?_
  · have data := Morphism.parse (fun i => (a i).F) h
    exact (ready data.source s).count
  · let r := fun i => degree (u i) (s i)
    exact letter (α := Σ i, Fin (r i)) (Γ := Γ.bindFin r)
      (u := fun z => u z.1) (v := fun z => v z.1)
      (fun z => a z.1) (h.liftFin r) (fun z => s z.1)
      (fun z => z.2) (Num.finIndex Γ r)

structure NaturalInput where
  m : ℕ
  k : ℕ
  c : Cover (Fin m)
  d : Cover (Fin k)
  a : Arrow c d
  s : large c.denote

theorem polynomial :
    CoreRAM.Polynomial (fun x : NaturalInput => x.a.F.input)
      (fun x => table (x.a.move x.s)) := by
  apply CoreRAM.polynomial
  intro α Γ e h
  exact putTable (fun i => (e i).a) h (fun i => (e i).s)

/-- Only the two covers and the target lifts of the original generator
images are sent to the machine. The chosen charts and their degrees are
not input fields. -/
theorem natural :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m k : ℕ) (c : Cover (Fin m)) (d : Cover (Fin k))
      (a : Arrow c d) (s : large c.denote),
      9 ≤ degree c s ∧ degree c s ≤ m ∧
      (a.move s).altCongrHom = ((coordinates c s).symm.trans a.iso).trans
        (coordinates d (a.right s)) ∧
      RunsIn p a.F.input (table (a.move s)) ((a.F.input.length+2)^b) := by
  obtain ⟨p,b,go⟩ := polynomial
  exact ⟨p,b,fun m k c d a s =>
    ⟨nine c s,small c s,NaturalModel.induced_eq _ _ _,go ⟨m,k,c,d,a,s⟩⟩⟩

end GI.LogSquared.Alphabet
end
