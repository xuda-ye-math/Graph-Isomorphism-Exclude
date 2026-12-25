module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Decision
public import GIMachine.First.Affine.Chart.Locate.Subgroup.Derived
public import GIMachine.First.Quartic.LabelScheme.Roster
public import GIMachine.First.Image.Normal

@[expose] public section

/-!
# Group operations on a numbered solvable frame

A restriction changes the group type while keeping the same permutation
degree. The generator list on the restricted frame recovers the original
ordered list, including repeated entries.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Selection

open Formula Image GI.FiniteAlgebra
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {α : Type} {Γ : Context α} {F : α → Frame}

def Gens (Γ : Context α) (F : α → Frame) (l : ∀ i, List (F i).N.G) :=
  PermList Γ (fun i => (l i).map (F i).act)

variable {l k : ∀ i, List (F i).N.G}

theorem generators (h : Data Γ F) : Gens Γ F (fun i => (F i).N.gens) := h.gens

namespace Gens

theorem count (h : Gens Γ F l) : Num Γ (fun i => (l i).length) :=
  (PermList.count h).congr (fun _ => List.length_map _)

theorem pull {β : Type} {Δ : Context β} (h : Gens Γ F l) (e : β → α)
    (r : Γ.Key → Δ.Key) (hr : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Gens Δ (fun z => F (e z)) (fun z => l (e z)) := Word.pull h e r hr

theorem reindex {β : Type} (h : Gens Γ F l) (e : β → α) :
    Gens (Γ.reindex e) (fun z => F (e z)) (fun z => l (e z)) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (h : Gens Γ F l) (t : α → ℕ) :
    Gens (Γ.bindFin t) (fun z => F z.1) (fun z => l z.1) := h.pull Sigma.fst some (fun _ _ => rfl)

theorem entry (h : Gens Γ F l) (hn : Num Γ (fun i => (F i).n)) :
    Scan.Table (Γ.bindFin fun i => (l i).length)
      (fun z => (F z.1).act ((l z.1).get z.2)) :=
  Atom.Probe.read (fun i => (F i).view) l hn h

theorem single {x : ∀ i, (F i).N.G} (hx : Scan.Table Γ (fun i => (F i).act (x i))) :
    Gens Γ F (fun i => [x i]) := (PermList.empty _).cons hx

theorem append (h : Gens Γ F l) (g : Gens Γ F k) : Gens Γ F (fun i => l i ++ k i) := by
  apply Word.congr (PermList.append h g)
  intro i
  simp only [List.map_append]

theorem compact (h : Gens Γ F l) (hn : Num Γ (fun i => (F i).n)) :
    Gens Γ F (fun i => (F i).N.compact (l i)) :=
  Atom.Probe.short (fun i => (F i).view) l hn h

theorem contains (h : Gens Γ F l) (g : Gens Γ F k) (hn : Num Γ (fun i => (F i).n)) :
    Num Γ (fun i => bit ((F i).N.contains (l i) (k i) = true)) := by
  apply (PermList.included g h hn).congr
  intro i
  simp only [listGroup_map,Subgroup.map_le_map_iff_of_injective (F i).faithful,
    Dispatch.Frame.contains_iff]

theorem member (h : Gens Γ F l) {g : ∀ i, (F i).N.G}
    (hg : Scan.Table Γ (fun i => (F i).act (g i))) (hn : Num Γ (fun i => (F i).n)) :
    Num Γ (fun i => bit (g i ∈ listGroup (l i))) := by
  apply (PermList.member h hg hn).congr
  intro i
  simp only [listGroup_map,Subgroup.mem_map_iff_mem (F i).faithful]

theorem restricted (h : Gens Γ F l) :
    Gens Γ (fun i => (F i).restrict (l i)) (fun i => ((F i).N.restrict (l i)).gens) := by
  apply Word.congr h
  intro i
  change (Codec.permutation _).list.put ((l i).map (F i).act) =
    (Codec.permutation _).list.put
      ((Transport.asMembers _ (l i) rfl).map ((F i).act.comp (listGroup (l i)).subtype))
  rw [Transport.asMembers,List.map_map]
  exact congrArg (Codec.permutation _).list.put
    (List.attach_map_val (l := l i) (f := (F i).act)).symm

theorem project {t : ∀ i, List (listGroup (l i))}
    (h : Gens Γ (fun i => (F i).restrict (l i)) t) :
    Gens Γ F (fun i => (t i).map (listGroup (l i)).subtype) := by
  apply Word.congr h
  intro i
  simp only [List.map_map]
  rfl

theorem normal (h : Gens Γ F l) (g : Gens Γ F k) (hn : Num Γ (fun i => (F i).n)) :
    Gens Γ F (fun i => NormalList.compute (F i).N.π (F i).N.points (l i) (k i)) := by
  apply Word.congr (PermList.normal h g hn)
  intro i
  exact congrArg (Codec.permutation _).list.put (normal_map (F i).N.π (F i).N.faithful
    (F i).N.points (F i).N.full (F i).act (F i).faithful (F i).size _ _).symm

end Gens

end GI.RAM.First.Quartic.Inflation.Solvable.Selection
