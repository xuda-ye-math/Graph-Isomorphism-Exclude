module

public import GIMachine.First.Restrict.Columns
public import GIMachine.First.Restrict.Compress
public import GIMachine.First.Restrict.Single
public import GIMachine.First.Seed.Projection
public import GIReduce.Table.Block.Evaluate

@[expose] public section

/-!
# Uniform instances of the orbit restriction problem

Only the old packet and the center index are available on the machine.
The source group and its action witness the semantic specification and
are absent from the compiled program's input context.
-/

noncomputable section

namespace GI.RAM.First.Restrict

open Tables Formula

def finish (shorten : Bool) (q : Packet) : Packet :=
  ⟨q.degree, q.rows, q.body.1,
    fun a b => if shorten then Window.compact (q.body.2 a b) else q.body.2 a b⟩

theorem finish_false (q : Packet) : finish false q = q := rfl

variable {G : Type} [Group G] {d p : ℕ} (R : Faithful.Numbered d p G) (t : Tables.Input G)
    (i : Fin t.rows)

theorem compact_project (r : Answer G) :
    Window.compact (r.map (GeneratorCoset.project R.action)) =
      (shrink R r).map (GeneratorCoset.project R.action) := by
  cases r with
  | none => rfl
  | some a =>
    change some (GeneratorCoset.mk (compressGenerators (a.generators.map R.action)) _) =
      some (GeneratorCoset.mk ((Fibers.compress R a.generators).map R.action) _)
    rw [Fibers.compress_map]
    rfl

theorem finish_true :
    finish true (t.packet R) =
      ⟨p, t.rows, (t.packet R).body.1, fun a b =>
        (Tree.compress R t.cell a b).map (GeneratorCoset.project R.action)⟩ := by
  have e : (fun a b => Window.compact ((t.packet R).body.2 a b)) =
      (fun a b => (Tree.compress R t.cell a b).map (GeneratorCoset.project R.action)) :=
    funext fun a => funext fun b => compact_project R (t.cell a b)
  exact congrArg (fun f => Packet.mk p t.rows ((t.packet R).body.1,f)) e

structure Job where
  source : Packet
  center : ℕ
  raw : Packet
  valid : ∃ (G : Type) (_ : Group G) (d p : ℕ) (R : Faithful.Numbered d p G)
    (t : Tables.Input G) (i : Fin t.rows),
    source = t.packet R ∧ center = i.val ∧ raw = (t.orbit R i).packet R

namespace Job

def ofInput : Job :=
  ⟨t.packet R, i.val, (t.orbit R i).packet R, G, inferInstance, d, p, R, t, i, rfl, rfl, rfl⟩

variable (z : Job)

def query := Codec.nat.put z.center ++ z.source.encode

def points := roster z.source z.center

theorem degree : z.source.degree = z.raw.degree := by
  rcases z with ⟨_, _, _, G, inst, d, p, R, t, i, rfl, rfl, rfl⟩
  rfl

theorem rows : z.points.length = z.raw.rows := by
  rcases z with ⟨_, _, _, G, inst, d, p, R, t, i, rfl, rfl, rfl⟩
  exact roster_length R t i

theorem pairs : pairList z.source z.points = columns z.raw := by
  rcases z with ⟨_, _, _, G, inst, d, p, R, t, i, rfl, rfl, rfl⟩
  exact pairList_eq R t i

theorem small (k : ℕ) :
    (Codec.nat.list.put (rounds z.source z.center k)).length ≤ limit z.source.rows := by
  rcases z with ⟨_, _, _, G, inst, d, p, R, t, i, rfl, rfl, rfl⟩
  exact rounds_length R t i k

theorem within (j : Fin z.raw.rows) : atIndex z.points j.val < z.source.rows := by
  rcases z with ⟨_, _, _, G, inst, d, p, R, t, i, rfl, rfl, rfl⟩
  change atIndex (roster (t.packet R) i.val) j.val < t.rows
  rw [atIndex_eq R t i j]
  exact ((listAt R t i).atRow j).isLt

def old (j : Fin z.raw.rows) : Fin z.source.rows := ⟨_, z.within j⟩

theorem selected (a b : Fin z.raw.rows) :
    (Faithful.Payload.cosetCodec z.source.degree).option.put
      (z.source.body.2 (z.old a) (z.old b)) =
    (Faithful.Payload.cosetCodec z.raw.degree).option.put (z.raw.body.2 a b) := by
  rcases z with ⟨_, _, _, G, inst, d, p, R, t, i, rfl, rfl, rfl⟩
  let q := ofInput R t i
  have e (j : Fin q.raw.rows) : q.old j = (listAt R t i).atRow j :=
    Fin.ext (atIndex_eq R t i j)
  change (Faithful.Payload.cosetCodec p).option.put
    ((t.packet R).body.2 (q.old a) (q.old b)) = _
  exact congrArg (Faithful.Payload.cosetCodec p).option.put
    (congrArg₂ (t.packet R).body.2 (e a) (e b))

theorem size : z.query.length+1 ≤ 2*(z.source.encode.length+2) := by
  rcases z with ⟨_, _, _, G, inst, d, p, R, t, i, rfl, rfl, rfl⟩
  change (Codec.nat.put i.val ++ (t.packet R).encode).length+1 ≤ 2*((t.packet R).encode.length+2)
  simp only [Packet.encode, Input.packet, List.length_append, Codec.nat_length]
  omega

end Job

end GI.RAM.First.Restrict
