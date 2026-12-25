module

public import GIE.Nested.Visible
public import GIE.Subsets.Program

@[expose] public section

/-! # Calling the second test inside the first coset -/

noncomputable section
namespace GIE.Nested

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted

variable {u c : ℕ}

open GI.RAM.First.Quartic.Inflation GIE.Machine
variable {α : Type} {Γ : Context α} {y : α → Live}

theorem Active.second (h : Active Γ y) : Word Γ (fun i => (y i).second.input) := by
  let n i := (y i).data.gens.length
  have t := h.original
  have U := union_word t.left
  have d := t.liftFin n
  have w := mapped_entry (fun i => (y i).data.gens) (fun i => (y i).data.embedding)
    h.restricted.perms h.restricted.degree
  obtain ⟨a,b⟩ := d.evaluate (fun z => ((y z.1).data.gens.get z.2).val) w
  have u := induced_table (Γ := Γ.bindFin n)
    (u := fun z => (y z.1).q.u) (H := fun z => (y z.1).H) (A := fun z => (y z.1).A)
    (fun z => (y z.1).ρ) (fun z => (y z.1).keeps) (fun z => (y z.1).data.gens.get z.2)
    d.size (U.liftFin n) a
  have comb := combine_word d.marks (U.count.liftFin n) b u
  have R := Atom.Probe.mapTables (l := fun i => (y i).data.gens)
    (fun i g => combine ((y i).μ g) (induced (y i).A (y i).ρ (y i).keeps g)) h.restricted.count comb
  obtain ⟨r,s⟩ := t.evaluate (fun i => (y i).z.rep) h.rep
  have X := encode_word (A := fun i => (y i).A) t.size t.marks U
    (Scan.Table.identity t.size) (Scan.Table.identity t.marks) t.left
  have Y := encode_word (A := fun i => (y i).A) t.size t.marks U r s t.right
  exact Rows.Visible.write (x := fun i => (y i).second)
    ⟨h.restricted,t.marks.add U.count,R,X,Y⟩

abbrev Provider (k : ℕ) (S : CoprimeSolver) :=
  Routine k Subsets.Request.t Subsets.Request.input (fun q => q.reply S)

theorem live_program {k : ℕ} {S : CoprimeSolver} (h : Provider (k+1) S) :
    Routine k (fun y : Live => y.q.t) Live.input (fun y => y.update S) := by
  have a := (Routine.pull (Rows.routine h) Live.second).call (z := Live.input) Live.input
    (fun _ w => w) (fun f w => (active (y := f) w).second)
  apply Routine.post a
  intro α Γ f w
  obtain ⟨r,c⟩ := readPair w
  have d := active (y := f) r
  have b := Subsets.place_word (Γ := Γ) (G := fun i => (f i).q.G) (H := fun i => (f i).H)
    (v := fun i => (f i).q.v)
    (fun i => (f i).q.D.embedding) (fun i => (f i).H.subtype)
    (fun i => (f i).z.rep) (fun i => ((f i).second.solve S).answer) d.original.group.degree d.rep c
  exact b

end GIE.Nested
