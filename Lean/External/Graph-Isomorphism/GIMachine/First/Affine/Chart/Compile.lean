module

public import GIMachine.First.Affine.Chart.Points

@[expose] public section

/-!
# Compiling a chart on an ordered generator list

The same order indicator selects the degree and the generator
tables. All generators, including duplicate labels, are traversed
in their original order. Only the small branch reads the order as
a unary field.
-/

namespace GI.RAM.First.Affine.Chart

open Formula GI.Tables GI.Tables.Fixed

structure SeedComputer : Prop where
  run : ∀ {α : Type} {Γ : Context α} (z : α → Job), Input Γ z → Seeded Γ z
  test : ∀ {α : Type} {Γ : Context α} (a : ℕ) (z : α → Job), Seeded Γ z →
    Num Γ (fun i => Image.bit ((z i).Small a))
  order : ∀ {α : Type} {Γ : Context α} (a : ℕ) (z : α → Job), Seeded Γ z →
    (∀ i, (z i).Small a) → Num Γ (fun i => (z i).w.order)

variable {α : Type} {Γ : Context α} {a : ℕ} (z : α → Job) (K : ∀ i, Node (z i).x)

def Known (Γ : Context α) (c : ∀ i, Radical.Column (z i).B a) :=
  Num Γ (fun i => (c i).degree) ∧
  Image.PermList Γ (fun i => (K i).gens.map (c i).space.action.toPerm)

theorem Known.congr {c c' : ∀ i, Radical.Column (z i).B a}
    (h : Known z K Γ c) (he : ∀ i, c i = c' i) : Known z K Γ c' :=
  funext he ▸ h

theorem known_cases (c : ∀ i, Radical.Column (z i).B a) (p : α → Prop)
    (hp : Num Γ (fun i => Image.bit (p i)))
    (yes : Known (fun i => z i.val) (fun i => K i.val)
      (Γ.reindex (@Subtype.val α p)) (fun i => c i.val))
    (no : Known (fun i => z i.val) (fun i => K i.val)
      (Γ.reindex (@Subtype.val α (fun i => ¬p i))) (fun i => c i.val)) :
    Known z K Γ c :=
  ⟨Image.cases_word hp yes.1 no.1, Image.cases_word hp yes.2 no.2⟩

variable (o : OrbitComputer) (h : Seeded Γ z) (hk : Image.Given Γ (fun i => (z i).x) K)

theorem gen_entry (h : Seeded Γ z) (hk : Image.Given Γ (fun i => (z i).x) K) :
    Scan.Table (Γ.bindFin fun i => (K i).gens.length)
      (fun j => ((K j.1).gens.get j.2).val) :=
  Atom.Probe.entries (l := fun i => (K i).gens) (f := fun i => (z i).x.P.subtype)
    hk h.data.size

theorem from_entries (c : ∀ i, Radical.Column (z i).B a)
    (hk : Image.Given Γ (fun i => (z i).x) K)
    (hd : Num Γ (fun i => (c i).degree))
    (ht : Scan.Table (Γ.bindFin fun i => (K i).gens.length)
      (fun j => (c j.1).space.action.toPerm ((K j.1).gens.get j.2))) :
    Known z K Γ c :=
  ⟨hd,Atom.Probe.mapTables (l := fun i => (K i).gens) (fun i => ⇑(c i).space.action.toPerm)
    (Image.Data.count (x := fun i => (z i).x) (l := fun i => (K i).gens) hk) ht⟩

section Tables

variable (g : ∀ i, (z i).x.P) (hg : Scan.Table Γ (fun i => (g i).val))

include o h hg

theorem small_table (b : NumberComputer) (hs : ∀ i, (z i).Small a)
    (hn : Num Γ (fun i => (z i).w.order)) :
    Scan.Table Γ (fun i => ((z i).smallColumn (hs i)).space.action.toPerm (g i)) := by
  let n := fun i => (z i).w.reps.length * (z i).w.order
  have hd : Num Γ n := (count o z h).mul hn
  have hi := hg.inv h.data.size
  have hu := small_value o (fun j : Σ i, Fin (n i) => z j.1) (h.liftFin n)
    (fun j => (g j.1)⁻¹) (hi.liftFin n) b (fun j => hs j.1)
    (hn.liftFin n) Sigma.snd (Num.finIndex Γ n)
  exact Scan.table hd hu

theorem large_table {aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a}
    (b : LetterComputer aut) (hs : ∀ i, ¬ (z i).Small a) :
    Scan.Table Γ (fun i => ((z i).largeColumn aut (hs i)).space.action.toPerm (g i)) := by
  let n := fun i => (z i).w.reps.length * (z i).size aut (hs i)
  have hn := b.size z h hs
  have hd : Num Γ n := (count o z h).mul hn
  have hi := hg.inv h.data.size
  have hu := large_value o (fun j : Σ i, Fin (n i) => z j.1) (h.liftFin n)
    (fun j => (g j.1)⁻¹) (hi.liftFin n) b (fun j => hs j.1)
    (hn.liftFin n) Sigma.snd (Num.finIndex Γ n)
  exact Scan.table hd hu

end Tables

include o h hk

theorem small_known (b : NumberComputer) (hs : ∀ i, (z i).Small a)
    (hn : Num Γ (fun i => (z i).w.order)) :
    Known z K Γ (fun i => (z i).smallColumn (hs i)) := by
  let m := fun i => (K i).gens.length
  refine from_entries z K _ hk ((count o z h).mul hn) ?_
  exact small_table (fun j : Σ i, Fin (m i) => z j.1) o (h.liftFin m)
    (fun j => (K j.1).gens.get j.2) (gen_entry z K h hk) b (fun j => hs j.1) (hn.liftFin m)

theorem large_known {aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a}
    (b : LetterComputer aut) (hs : ∀ i, ¬ (z i).Small a) :
    Known z K Γ (fun i => (z i).largeColumn aut (hs i)) := by
  let m := fun i => (K i).gens.length
  refine from_entries z K _ hk ((count o z h).mul (b.size z h hs)) ?_
  exact large_table (fun j : Σ i, Fin (m i) => z j.1) o (h.liftFin m)
    (fun j => (K j.1).gens.get j.2) (gen_entry z K h hk) b (fun j => hs j.1)

omit h hk in
theorem compile (r : Rates) (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (s : SeedComputer) (b : NumberComputer) (l : LetterComputer aut) : ActionComputer r aut where
  run {α} {Γ} z K hx hK := by
    let p := fun i => (z i).Small a
    have hz := s.run z hx
    refine known_cases z K (fun i => (z i).column r aut) p (s.test a z hz) ?_ ?_
    · let e := @Subtype.val α p
      let v := fun j => z (e j)
      have hp : ∀ j, (v j).Small a := fun j => j.property
      have ht := hz.reindex e
      have hh := small_known v (fun j => K (e j)) o ht (hK.reindex e) b hp (s.order a v ht hp)
      exact Known.congr _ _ hh (fun j => ((v j).selected_small r aut (hp j)).symm)
    · let e := @Subtype.val α (fun i => ¬p i)
      let v := fun j => z (e j)
      have hp : ∀ j, ¬ (v j).Small a := fun j => j.property
      have hh := large_known v (fun j => K (e j)) o (hz.reindex e) (hK.reindex e) l hp
      exact Known.congr _ _ hh (fun j => ((v j).selected_large r aut (hp j)).symm)

end GI.RAM.First.Affine.Chart
