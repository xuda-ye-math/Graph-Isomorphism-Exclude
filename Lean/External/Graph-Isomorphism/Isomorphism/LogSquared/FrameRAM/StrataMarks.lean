module

public import Isomorphism.LogSquared.FrameRAM.StrataLetters

@[expose] public section

/-! # Reading the active letter marks in every extended context -/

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
open Local Local.Tape GI.RAM.ShortRead GI.LogSquared.Positions
open GI.RAM.Auxiliary.SingleExponential.Double
open scoped _root_.Classical
namespace Numbered
variable {p : α → Node} {d : ∀ i, RegularOrder (p i).v.P.T (p i).Y} {c : ink p d}
variable (h : Word Γ (fun i => marks (p i) (d i) (c i)))
include h

theorem readLine {β : Type} {Δ : Formula.Context β} {e : β → α} (k : Inclusion Γ Δ e)
    (j : ∀ i, (p (e i)).v.P.I) (hj : Num Δ (fun i => Roster.rank (d (e i)).sites (j i))) :
    Word Δ (fun i => line (p (e i)) (d (e i)) (c (e i)) (j i)) :=
  Tape.read (l := fun i => (d (e i)).sites)
    (c := fun i => line (p (e i)) (d (e i)) (c (e i))) (h.weaken k) j hj

theorem markCount : Num Γ (fun i => (d i).sites.rows.length) :=
  series_count (f := fun i j => line (p i) (d i) (c i) ((d i).sites.rows.get j)) h

theorem orderFromMarks (m : Num Γ (fun i => (d i).tail.rows.length)) :
    RegularOrder.Read Γ d := by
  refine ⟨markCount h,m,?_⟩
  intro β Δ e k j hj
  have w := readLine h k (fun i => (d (e i)).sites.rows.get (j i))
    (hj.congr fun i => (Roster.rank_at _ (j i)).symm)
  unfold line at w
  exact (read_join (read_join w).1).2

set_option maxHeartbeats 520000 in
theorem tablesFromMarks : Tables p Γ d c := by
  refine ⟨⟨markCount h,?_⟩,⟨markCount h,?_⟩,?_,?_,?_⟩
  · intro β Δ e k j hj
    have w := readLine h k j hj
    unfold line at w
    exact (read_join (read_join (read_join w).2).1).1
  · intro β Δ e k j hj
    have w := readLine h k j hj
    unfold line at w
    exact (read_join (read_join (read_join w).2).1).2
  · intro β Δ e k j hj
    have w := readLine h k j hj
    unfold line at w
    exact (read_join (read_join w).1).1
  · intro β Δ e k v hj hv g hg
    have w := readLine h k (fun i => (v i).1) hj
    unfold line at w
    exact lookup (s := fun i => (c (e i)).vec (v i).1)
      (t := fun i => (d (e i)).labels (v i).1)
      (f := fun i x y => bit (testVector (p (e i)).v.P.L (v i).1 y x))
      (read_join (read_join (read_join w).2).2).1 (fun i => (v i).2) g hv hg
  intro β Δ e k v hj hv g hg
  have w := readLine h k (fun i => (v i).1) hj
  unfold line at w
  exact lookup (s := fun i => (c (e i)).dual (v i).1)
    (t := fun i => (d (e i)).labels (v i).1)
    (f := fun i x y => bit (testForm (p (e i)).v.P.L (v i).1 y x))
    (read_join (read_join (read_join w).2).2).2 (fun i => (v i).2) g hv hg

end Numbered

end Node

end GI.LogSquared.FrameRAM
end
