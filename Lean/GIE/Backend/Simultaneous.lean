module

public import GIE.Backend.Diagonal
public import GIE.Backend.Array
public import GIE.Machine.Branch
public import GIMachine.First.Quartic.LabelScheme.Roster
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-! # A diagonal table combines many complete cosets, including the empty list -/

noncomputable section
namespace GIE

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation Machine

structure Present {α : Type} (Γ : Context α) {G : α → Type} [∀ i, Group (G i)]
    {v t : α → ℕ} (D : ∀ i, Acting (G i) (v i) (t i)) : Prop where
  param : Num Γ t
  degree : Num Γ v
  perms : PermList Γ (fun i => (D i).gens.map (D i).embedding)

namespace Present

variable {α : Type} {Γ : Context α} {G : α → Type} [∀ i, Group (G i)]
    {v t n : α → ℕ} {D : ∀ i, Acting (G i) (v i) (t i)} (h : Present Γ D)
include h

theorem count : Num Γ (fun i => (D i).gens.length) :=
  h.perms.count.congr fun _ => List.length_map _

theorem diagonal (a : ∀ i, Fin (n i) → Option (GeneratorCoset (G i))) (hn : Num Γ n) :
    Word Γ (fun i => (D i).tableHeader (Cells.diagonal (a i))) := by
  refine Acting.tableHeader_word D _ (Acting.header_word D h.param h.degree h.perms) hn ?_
  exact Atom.Probe.mapTables (l := fun i => (D i).gens)
    (fun _ _ => 1) h.count (Scan.Table.identity (hn.liftFin _))

theorem shortened {b : α → ℕ} {X : ∀ i, Set (G i)} (y : ∀ i, Fiber (X i) (b i))
    (w : Word Γ (fun i => Solvable.reply (D i).embedding (y i).answer)) :
    Word Γ (fun i => Solvable.reply (D i).embedding ((D i).shorten (y i)).answer) :=
  (Restrict.compact_word h.degree
    (r := fun i => (y i).answer.map (GeneratorCoset.project (D i).embedding)) w).congr
    fun i => (D i).shortened (y i)

end Present

namespace Backend.Tables

variable {k l : ℕ} (S : Backend.Tables l)

def meet {v t n : ℕ} {G : Type} [Group G] (D : Acting G v t)
    (a : Fin n → Option (GeneratorCoset G)) :=
  D.shorten ((D.table (Cells.diagonal a)).result S)

theorem simultaneous {ι : Type*} {G : ι → Type} [∀ i, Group (G i)]
    {v t n : ι → ℕ} {x : ι → Bits}
    (D : ∀ i, Acting (G i) (v i) (t i))
    (a : ∀ i, Fin (n i) → Option (GeneratorCoset (G i)))
    (h : k+1 ≤ l) (hm : Count x n)
    (hd : ∀ {α : Type} {Γ : Context α} (e : α → ι), Word Γ (fun i => x (e i)) →
      Present Γ (fun i => D (e i)))
    (hs : Routine (k+8) (fun z : Positions n => t z.1) (indexed x n)
      (fun z => Solvable.reply (D z.1).embedding (a z.1 z.2))) :
    Routine k t x (fun i => Solvable.reply (D i).embedding (S.meet (D i) (a i)).answer) := by
  let c := fun i => Cells.diagonal (a i)
  have header : Transform x (fun i => (D i).tableHeader (c i)) :=
    fun e w => (hd e w).diagonal (fun i => a (e i)) (hm e w)
  have row : Routine (k+8) (fun z : Pairs n => t z.1.1) (indexed (indexed x n) (fun i => n i.1))
      (fun z => Solvable.reply (D z.1.1).embedding ((c z.1.1).get z.1.2 z.2)) := by
    refine Routine.branch (fun z => z.1.2 = z.2) ?_ ?_ ?_
    · intro α Γ e w
      obtain ⟨hj,u⟩ := readNat w
      have hi := (readNat u).1
      exact (Quartic.LabelScheme.bit_eq_num hi hj).congr fun i => congrArg bit
        (propext Fin.val_inj)
    · refine Routine.pre ((hs.pull (fun z : {u : Pairs n // u.1.2 = u.2} => z.val.1)).congr ?_) ?_
      case refine_2 => exact fun _ hw => (readNat hw).2
      intro z
      simp only [Function.comp_apply,c,Cells.diagonal,Cells.diag,ite_eq_left z.property]
    · apply Routine.poly
      intro α Γ e _
      exact (Word.bit _ false).congr fun i => by
        simp only [c,Cells.diagonal,Cells.diag,ite_eq_right (e i).property]
        rfl
  have b := S.array D c h hm header row
  refine (b.call x (Transform.refl x) (Transform.refl x)).post ?_
  intro α Γ e w
  obtain ⟨u,y⟩ := readPair w
  exact (hd e u).shortened (fun i => ((D (e i)).table (c (e i))).result S) y

end Backend.Tables
end GIE
