module

public import Isomorphism.First.Quartic.Ordinary.Regular.Ports
public import Isomorphism.First.Alternative.Ordinary.Substitute

@[expose] public section

/-!
# Substitution on the actual path of a structural dialogue

The source program producing the structural requests calls a fixed
selector. For each reached request the replacement may use its saved
word. Its log is independent of the saved word. We recover both order
and multiplicity of the child and external calls after substitution.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.RAM.OrdinaryControl GI.Tasks
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Channel Eval)

universe u v

variable {k d : ℕ} {X : Type*}

def witness (k d : ℕ) : Context k d where
  base := (State.initial []).set 26 (Codec.nat.put d)
  degree := rfl
  ports := by
    constructor <;> intro i hi <;>
      rw [State.set_other _ (show i ≠ 26 by omega)] <;> simp [State.initial]

def schedule (k d : ℕ) (input output : X → Bits) : Channel X (Context k d) where
  saved := 34+k
  stop := 35+k
  apart := by omega
  request q := slot (input q)
  reply q := slot (output q)
  request_clean _ a := slot_free _ a _ (by omega)
  reply_clean _ a := slot_free _ a _ (by omega)

variable {B : Branch.{u,v,0}} {Q : Type} {R : Q → Type}
    (W : Wire B R) (P : B.Program R) (f : ∀ z, R z) (x : B.Node)

def Run (k d : ℕ) (p : Block) (input output : Bits)
    (children : List (B.Child x)) (queries : List Q) (limit fee : ℕ) : Prop :=
  ∃ l : List (Wire.Label B Q x),
    l.filterMap Sum.getLeft? = children ∧ l.flatMap (Wire.requests P f x) = queries ∧
      ∀ w : Bits, w.length ≤ limit →
        ∃ m, Eval (W.channel P f x k d) p (held input w) (held output w) l m ∧ m ≤ fee

variable {W P f x}

theorem Run.weaken {p : Block} {input output : Bits} {l z} {limit fee limit' fee' : ℕ}
    (h : Run W P f x k d p input output l z limit fee)
    (hlim : limit' ≤ limit) (hfee : fee ≤ fee') :
    Run W P f x k d p input output l z limit' fee' := by
  obtain ⟨log,hc,hq,g⟩ := h
  refine ⟨log,hc,hq,fun w hw => ?_⟩
  obtain ⟨m,run,hm⟩ := g w (hw.trans hlim)
  exact ⟨m,run,hm.trans hfee⟩

theorem Run.dispatch {p q : Block} {input output : Bits} {l z} {limit fee : ℕ} (b : Bool)
    (h : Run W P f x k d (if b then q else p) input output l z limit fee) :
    Run W P f x k d (OrdinaryControl.choose p q) (b :: input) output l z limit (3+fee) := by
  obtain ⟨log,hc,hq,g⟩ := h
  refine ⟨log,hc,hq,fun w hw => ?_⟩
  obtain ⟨m,run,hm⟩ := g w hw
  exact ⟨_,choose_run rfl b run,Nat.add_le_add_left hm _⟩

theorem splice {input output : X → Bits} {p sub : Block} {start final : Bits}
    {path : List X} {n bound limit : ℕ} {children : X → List (B.Child x)}
    {queries : X → List Q}
    (h : Eval (schedule k d input output) p (slot start) (slot final) path n)
    (hn : n ≤ limit)
    (g : ∀ q ∈ path, Run W P f x k d sub (input q) (output q)
      (children q) (queries q) limit bound) :
    Run W P f x k d (p.substitute sub) start final (path.flatMap children)
      (path.flatMap queries) 0 (n*(bound+1)) := by
  classical
  let log := fun q => if hq : q ∈ path then (g q hq).choose else []
  have parts (q) (hq : q ∈ path) :
      (log q).filterMap Sum.getLeft? = children q ∧
      (log q).flatMap (Wire.requests P f x) = queries q ∧
      ∀ w : Bits, w.length ≤ limit → ∃ m,
        Eval (W.channel P f x k d) sub (held (input q) w) (held (output q) w) (log q) m ∧
        m ≤ bound := by
    unfold log
    rw [dite_eq_left hq]
    exact (g q hq).choose_spec
  refine ⟨path.flatMap log,?_,?_,?_⟩
  · rw [List.filterMap_flatMap]
    exact List.flatMap_congr fun q hq => (parts q hq).1
  · rw [List.flatMap_assoc]
    exact List.flatMap_congr fun q hq => (parts q hq).2.1
  intro w hw
  have he : w = [] := List.length_eq_zero_iff.mp (by omega)
  rw [he,held_empty,held_empty]
  apply h.substitute (D := W.channel P f x k d) (B := bound) rfl (witness k d) log
  intro q hq v hv
  change v.length ≤ ((slot start (witness k d)).reg (34+k)).length + n at hv
  rw [slot_free _ _ _ le_rfl,List.length_nil,Nat.zero_add] at hv
  obtain ⟨m,r,hm⟩ := (parts q hq).2.2 v (hv.trans hn)
  rw [held_eq,held_eq] at r
  exact ⟨m,r,hm⟩

end GI.Quartic.OrdinaryRAM.Regular

