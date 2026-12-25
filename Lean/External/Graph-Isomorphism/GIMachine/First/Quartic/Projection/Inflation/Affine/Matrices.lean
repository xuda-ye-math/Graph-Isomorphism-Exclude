module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.Chart

@[expose] public section

/-!
# Tabulating the homogeneous action on every spanning vector

Two nested loops run through the paired generators and the handles of
the upper interval. This gives the complete action even when some rows
are redundant or a coordinate vanishes identically.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Chart

open Formula Image GI.Faithful GI.Faithful.Layer
open scoped IsMulCommutative GI.Faithful.Layer.Slice

section Action

variable {d : ℕ} (t : TopQuestion d) (B U : Slice t.J) [v : B.VectorLayer U]
    {i : Fin t.q} {p : GeneratorCoset (Pair t)}
    (e : Site (t.quotient B) (B.passage U v.strict.le) i p)

def move (g : listGroup p.generators) (x : Additive (B.factor U)) : Additive (B.factor U) :=
  let := ChiefStep.section_normal (B := B.group) (U := U.group)
  (conjugate (B.factor U) e.left (B.characteristic U)).act g x

def table (g : listGroup p.generators) := (B.chart U).gens.map (move t B U e g)

def matrix (g : listGroup p.generators) := (table t B U e g).map (values (B.chart U))

def tables := Codec.nat.list.list.list.put ((members t p).map (matrix t B U e))

theorem tables_eq : Codec.nat.list.list.list.put ((members t p).map (matrix t B U e)) =
    tables t B U e := rfl

theorem matrix_eq (g : listGroup p.generators) :
    rows (B.chart U) (table t B U e g) = Codec.nat.list.list.put (matrix t B U e g) := rfl

end Action

variable {α : Type} {d : α → ℕ} {Γ : Context α} {t : ∀ a, TopQuestion (d a)}
    {B U : ∀ a, Slice (t a).J} {i : ∀ a, Fin (t a).q} [v : ∀ a, (B a).VectorLayer (U a)]
    {p : ∀ a, GeneratorCoset (Pair (t a))}
    (h : Chart Γ t B U i)
    (hb : ∀ a, (t a).J.cover.denominator ≤ (B a).group)
    (e : ∀ a, Site ((t a).quotient (B a)) ((B a).passage (U a) (v a).strict.le) (i a) (p a))

include h

set_option maxHeartbeats 600000 in
theorem action (g : ∀ a, listGroup (p a).generators)
    (hg : Scan.Table Γ (fun a => Wreath.square (t a).faithful (g a).val)) :
    Word Γ (fun a => rows ((B a).chart (U a))
      (table (t a) (B a) (U a) (e a) (g a))) := by
  let k := fun a => (U a).handles.length
  let x := fun z : Σ a, Fin (k a) => (U z.1).handles.get z.2
  let r := fun a => ((B a).suffix (U a) ((B a).characteristic (U a))).row
  let f := fun a y => move (t a) (B a) (U a) (e a) (g a) (r a y)
  have hx := Solvable.handle (J := fun z : Σ a, Fin (k a) => (t z.1).J)
    (U := fun z => U z.1) (h.degree.liftFin k) (h.upper.liftFin k) Sigma.snd (Num.finIndex Γ k)
  have hl := (h.lift k).toSlot.moved_table (fun z => (g z.1).val) (hg.liftFin k)
    (fun z => (x z).val) hx
  have hw := (h.lift k).read (fun z => moved (t z.1) (i z.1) (g z.1).val (x z).val) hl
    (fun z => f z.1 (x z))
    (fun z => moved_project (t z.1) (i z.1) (B z.1) (U z.1) (e z.1) (g z.1)
      (x z).val (r z.1 (x z)) rfl)
  apply (collect Codec.nat.list (fun a => (U a).handles)
    (fun a y => values ((B a).chart (U a)) (f a y)) (Solvable.handle_count h.upper) hw).congr
  intro a
  change _ = Codec.nat.list.list.put ((((U a).handles.map (r a)).map
    (move (t a) (B a) (U a) (e a) (g a))).map (values ((B a).chart (U a))))
  rw [List.map_map,List.map_map]
  rfl

set_option maxHeartbeats 600000 in
theorem entries
    (hg : PermList Γ (fun a => (p a).generators.map (Wreath.square (t a).faithful))) :
    Word (Γ.bindFin fun a => (members (t a) (p a)).length)
      (fun z => Codec.nat.list.list.put (matrix (t z.1) (B z.1) (U z.1) (e z.1)
        ((members (t z.1) (p z.1)).get z.2))) := by
  let k := fun a => (members (t a) (p a)).length
  let Z := Σ a, Fin (k a)
  let g : ∀ z : Z, ↥(listGroup (p z.1).generators) :=
    fun z => (members (t z.1) (p z.1)).get z.2
  have ht : Scan.Table (Γ.bindFin k) (fun z => Wreath.square (t z.1).faithful (g z).val) :=
    gen_tables (p := p) h.toSlot hg
  have hw := action (α := Z) (Γ := Γ.bindFin k) (d := fun z => d z.1) (t := fun z => t z.1)
    (B := fun z => B z.1) (U := fun z => U z.1) (i := fun z => i z.1) (v := fun z => v z.1)
    (p := fun z => p z.1) (h.lift k) (fun z => e z.1) g ht
  exact hw.congr (fun z => matrix_eq (t z.1) (B z.1) (U z.1) (e z.1) (g z))

set_option maxHeartbeats 600000 in
theorem actions
    (hg : PermList Γ (fun a => (p a).generators.map (Wreath.square (t a).faithful))) :
    Word Γ (fun a => tables (t a) (B a) (U a) (e a)) := by
  have out := collect Codec.nat.list.list (fun a => members (t a) (p a))
    (fun a => matrix (t a) (B a) (U a) (e a))
    (gen_count (t := t) (p := p) hg) (h.entries e hg)
  exact out.congr (fun a => tables_eq (t a) (B a) (U a) (e a))

set_option maxHeartbeats 600000 in
theorem input_word
    (hg : PermList Γ (fun a => (p a).generators.map (Wreath.square (t a).faithful)))
    (hr : Scan.Table Γ (fun a => Wreath.square (t a).faithful (p a).rep)) :
    Word Γ (fun a => input (t a) (B a) (U a) (hb a) (e a)) := by
  have gens := Listed.Pack.frame_word (numbered_gens (t := t) (p := p) hg)
  have basis := Listed.Pack.frame_word h.basis
  have offsets := Listed.Pack.frame_word (h.offsets e hg)
  have acts := Listed.Pack.frame_word (h.actions e hg)
  have m := h.toSlot.points
  have out := h.prime.put.append ((m.add m).put.append (h.count.put.append
    (gens.append (basis.append (offsets.append (acts.append (h.goal e hr)))))))
  exact out.congr (fun _ => rfl)

end GI.RAM.First.Quartic.Inflation.Affine.Chart
