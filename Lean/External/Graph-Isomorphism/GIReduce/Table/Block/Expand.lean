module

public import GIReduce.Table.Block.Request

@[expose] public section

/-!
# The block-pair procedure

Find a parent transporter before reading the aligned grid. Failed
transport or failed matching returns the empty answer immediately.
All continuations recompress, even on an invalid reply. This permits a
uniform length bound at the next layer of the block tree.
-/

namespace GI.Tables.Layer

open GI.Faithful

variable {G : Type} [Group G] {n m d s : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (p : Layer ρ σ) (a b : Fin m)
    (c : Fin n → Fin n → Answer G) (u : G)
    (r : Rates) (t : Tables.Input G)
    (hd : (p.children a).points.length ≤ d)

theorem moves {z : GeneratorCoset G} (h : transporter R σ a b = some z) :
    σ.act a z.rep = b := by
  have he := transporter_exact R σ a b
  rw [h] at he
  change z.rep ∈ {g | σ.act a g = b}
  rw [← he]
  exact mem_rightSet_self _ _

theorem unreachable (h : transporter R σ a b = none) :
    p.table (entries c) a b = ∅ := by
  have he := transporter_exact R σ a b
  rw [h] at he
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro g hg
  exact (show g ∈ (GeneratorCoset.interpret (none : Answer G)).solutions from
    he.symm ▸ (show g ∈ {z | σ.act a z = b} from ((p.table_iff _ _ _ _).mp hg).1))

def prepare : ℕ := t.measure R + m * (2 * R.gens.length) + (p.children a).points.length ^ 2

def reserve : ℕ :=
  let q := (p.children a).points.length
  (q + q * s) ^ 2 + 1

def send (z : (p.grid a c u).Assignment) : One.Dialogue r R t :=
  let w := p.request R a c u hd z
  let q : r.Request R t := ⟨w.overBase, w.allowed _ _⟩
  .charge ((q.val.measure R + p.reserve (s := s) a) * t.measure R ^ r.operation)
    (.ask q fun y => .done (p.read R a c u hd z y))

def align : One.Dialogue r R t :=
  match h : (p.grid a c u).find with
  | none => .done none
  | some _ => p.send R a c u r t hd ((p.grid a c u).success h)

def expand : One.Dialogue r R t :=
  .charge (p.prepare R a t * t.measure R ^ r.operation)
    (match transporter R σ a b with
    | none => .done none
    | some z => p.align R a c z.rep r t hd)

variable (f : ∀ q : r.Request R t, q.val.Reply)

theorem send_correct (z : (p.grid a c u).Assignment) (hc : Rectangle (entries c))
    (h : ∀ q ∈ (p.send R a c u r t hd z).requests f, q.val.Good s (f q)) :
    Exact ((p.send R a c u r t hd z).run f) (p.table (entries c) a (σ.act a u)) := by
  let w := p.request R a c u hd z
  let q : r.Request R t := ⟨w.overBase, w.allowed _ _⟩
  exact p.read_exact R a c u hd z hc _ (h q List.mem_cons_self)

theorem align_correct (hc : Rectangle (entries c))
    (h : ∀ q ∈ (p.align R a c u r t hd).requests f, q.val.Good s (f q)) :
    Exact ((p.align R a c u r t hd).run f) (p.table (entries c) a (σ.act a u)) := by
  revert h
  unfold align
  split
  · exact fun _ => (p.matching_failure a c u hc ‹_›).symm
  · exact p.send_correct R a c u r t hd f _ hc

theorem correct (hc : Rectangle (entries c))
    (h : ∀ q ∈ (p.expand R a b c r t hd).requests f, q.val.Good s (f q)) :
    Exact ((p.expand R a b c r t hd).run f) (p.table (entries c) a b) := by
  revert h
  unfold expand
  split
  · exact fun _ => (p.unreachable R a b c ‹_›).symm
  · rename_i z hz
    intro h
    have he := p.align_correct R a c z.rep r t hd f hc h
    rw [moves R a b hz] at he
    exact he

theorem compact : Compact s ((p.expand R a b c r t hd).run f) := by
  unfold expand
  split
  · exact fun _ h => by contradiction
  unfold align
  split
  · exact fun _ h => by contradiction
  · exact shrink_compact R _

end GI.Tables.Layer
