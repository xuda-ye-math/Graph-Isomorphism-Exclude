module

public import Isomorphism.LogSquared.FrameRAM.LocalInventory
public import Isomorphism.LogSquared.FrameRAM.LocalTape

@[expose] public section

/-! # Serializing a bounded two-variable table in row-major order -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.RAM.Auxiliary.SingleExponential.Double
namespace Tape

def grid {X Y : Type} (s : CoverTable X) (t : CoverTable Y) (f : X → Y → ℕ) :=
  store s fun x => store t fun y => ones (f x y)

theorem size_grid {X Y : Type} (s : CoverTable X) (t : CoverTable Y) (f : X → Y → ℕ)
    {N : ℕ} (h : 2 ≤ N) (m : s.rows.length ≤ N) (n : t.rows.length ≤ N)
    (b : ∀ x y, f x y ≤ N) : (grid s t f).length ≤ N^9 :=
  length s _ h (by simpa using m : s.rows.length ≤ N^1) fun x =>
    length t _ h (by simpa using n : t.rows.length ≤ N^1) fun y =>
      (by simpa using b x y : (ones (f x y)).length ≤ N^1)

variable {X Y : α → Type} {s : ∀ i, CoverTable (X i)} {t : ∀ i, CoverTable (Y i)}
    {f : ∀ i, X i → Y i → ℕ}

theorem lookup (w : Word Γ (fun i => grid (s i) (t i) (f i)))
    (x : ∀ i, X i) (y : ∀ i, Y i)
    (hx : Num Γ (fun i => Roster.rank (s i) (x i)))
    (hy : Num Γ (fun i => Roster.rank (t i) (y i))) :
    Num Γ (fun i => f i (x i) (y i)) :=
  read (l := t) (c := fun i v => ones (f i (x i) v))
    (read (l := s) (c := fun i u => store (t i) fun v => ones (f i u v)) w x hx) y hy

theorem write (s : ∀ i, CoverTable (X i)) (t : ∀ i, CoverTable (Y i))
    (f : ∀ i, X i → Y i → ℕ)
    (m : Num Γ (fun i => (s i).rows.length)) (n : Num Γ (fun i => (t i).rows.length))
    (w : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ (x : ∀ i, X (e i)) (y : ∀ i, Y (e i)),
      Num Δ (fun i => Roster.rank (s (e i)) (x i)) →
      Num Δ (fun i => Roster.rank (t (e i)) (y i)) →
      Num Δ (fun i => f (e i) (x i) (y i))) :
    Word Γ (fun i => grid (s i) (t i) (f i)) := by
  let k := fun i => (s i).rows.length
  let l := fun z : Σ i, Fin (k i) => (t z.1).rows.length
  have a : Inclusion Γ ((Γ.bindFin k).bindFin l) (fun z => z.1.1) :=
    ⟨some ∘ some,fun _ _ => rfl⟩
  apply tabulate s (fun i x => store (t i) fun y => ones (f i x y)) m
  apply tabulate (Γ := Γ.bindFin k) (fun z => t z.1)
    (fun z y => ones (f z.1 ((s z.1).rows.get z.2) y)) (n.liftFin k)
  exact w a (fun z => (s z.1.1).rows.get z.1.2) (fun z => (t z.1.1).rows.get z.2)
    ((numbered (Γ := Γ) s).liftFin l)
    (numbered (Γ := Γ.bindFin k) (fun z => t z.1))

end Tape
end Local

end Node

end GI.LogSquared.FrameRAM
end
