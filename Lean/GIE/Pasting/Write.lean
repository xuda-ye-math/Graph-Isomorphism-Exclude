module

public import GIE.Pasting.Entry

@[expose] public section

/-! # An explicit string contains one row marker and the incidence matrix -/

noncomputable section
namespace GIE.Pasting

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Actions

theorem coloring {P : ∀ i, Frame (n i) (b i)} {j : ∀ i, Fin (m i)}
    (hn : Num Γ n) (hb : Num Γ b) (hm : Num Γ m)
    (hj : Num Γ (fun i => (j i).val)) (h : Board Γ P) : View Γ (fun i => color (j i) (P i)) := by
  let s i := m i+n i*b i
  apply Mask.make (a := fun i => paint (j i) (P i)) (hm.add (hn.mul hb))
  apply split_num (j := Sigma.snd) (n := fun z : Pos s => n z.1*b z.1)
    (hm.liftFin s) (Num.finIndex Γ s) (fun z x => bit (paint (j z.1) (P z.1) x))
  · intro β e u r
    exact (Truth.same (x := fun z => j (e z).1) (y := u) ((hj.liftFin s).reindex e)
      r).iff fun _ => (first _ _ _).symm
  · intro β e u r
    have p : Board (Γ.bindFin s |>.reindex e) (fun z => P (e z).1) :=
      Word.reindex (h.lift s) e
    obtain ⟨a,c⟩ := digits (m := fun z => n (e z).1) (j := u) ((hb.liftFin s).reindex e) r
    exact (p.get (x := fun i => (u i).divNat) (y := fun i => (u i).modNat) a c).iff
      fun _ => by simp [paint]

theorem translate {P : ∀ i, Frame (n i) (b i)} {g : ∀ i, Maps (n i)} {r : ∀ i, Maps (b i)}
    (hn : Num Γ n) (hb : Num Γ b) (h : Board Γ P) (a : Scan.Table Γ g) (c : Scan.Table Γ r) :
    Board Γ (fun i x y => P i (g i x) (r i y)) := by
  let v := fun z : Pos n => b z.1
  apply Board.make hn hb
  have l := ((a.liftFin n).apply (j := Sigma.snd) (Num.finIndex Γ n)).liftFin v
  have m := ((c.liftFin n).liftFin v).apply (j := Sigma.snd) (Num.finIndex _ v)
  exact ((h.lift n).lift v).get (x := fun z => g z.1.1 z.1.2) (y := fun z => r z.1.1 z.2) l m

namespace Entry

structure Visible (Γ : Context α) (x : α → Entry) : Prop where
  group : Present Γ (fun i => (x i).D)
  width : Num Γ (fun i => (x i).b)
  count : Num Γ (fun i => (x i).m)
  actions : PermList Γ (fun i => (x i).D.gens.map (x i).ρ)
  first : Num Γ (fun i => (x i).i.val)
  second : Num Γ (fun i => (x i).j.val)
  left : Board Γ (fun i => (x i).P)
  right : Board Γ (fun i => (x i).Q)
  allowed : Candidate.Known Γ (fun i => (x i).z)

variable {x : α → Entry}

theorem Visible.localData (a : Visible Γ x) : Present Γ (fun i => (x i).E) :=
  ⟨a.group.param,a.width,Word.congr a.allowed.list fun i =>
    congrArg (Codec.permutation _).list.put ((x i).localGroup.generated (x i).D.degree).symm⟩

theorem Visible.target (a : Visible Γ x) : Board Γ (fun i => (x i).target) :=
  translate (P := fun i => (x i).Q) (g := fun _ => 1) (r := fun i => (x i).z.rep⁻¹) a.group.degree a.width a.right (Scan.Table.identity a.group.degree)
    (a.allowed.rep.inv a.width)

end Entry

end GIE.Pasting
