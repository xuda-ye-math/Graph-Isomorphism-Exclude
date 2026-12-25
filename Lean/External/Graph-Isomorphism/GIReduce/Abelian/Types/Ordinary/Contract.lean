module

public import GIReduce.Abelian.Types.Ordinary.Stamped
public import GIReduce.Abelian.Types.Ordinary.Mass
public import GIReduce.Abelian.Types.TicketPrices

@[expose] public section

/-!
# Contract of the stamped principal controller

The preliminary solver receives a numerical guard on arbitrary
histories. Its answer has semantic obligations when the probe and
normalization both denote the intended instance. These conditions
follow from the preceding valid answers on the same trace.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)

open GI.Bound GI.Tables GI.FiniteAlgebra.Transport

def vectorGood (t : q.LinearTicket F hu ha) (z : t.Reply) : Prop :=
  Ticket.Good q.leaf.simple q.leaf.positive t z

def markGood : (i : q.Mark F hu ha) → q.MarkReply F hu ha i → Prop
  | (.compare a x y,_) => fun z =>
    q.vectorGood F hu ha (.compare a x y) z ∧ Compact (q.linearCounts F hu ha).cover z
  | (.probe a,_) => fun z =>
    q.vectorGood F hu ha (.probe a) z ∧ Compact (q.linearCounts F hu ha).cover z
  | (.table I,_) => fun z => answers z = I.solutions
  | (.preliminary y,b) => fun z => q.ProbeGood F hu ha b → q.LinearReady F hu ha y →
    y.Good (q.principalInterpret F hu ha) z ∧ Compact (q.principalChart F hu ha).width z

def markGuard : q.Mark F hu ha → Prop
  | (.table I,_) => q.Permitted F he I
  | (.preliminary y,_) => q.LinearFits F hu ha y
  | _ => True

def markMass (i : q.Mark F hu ha) :=
  Ticket.mass (q.vectorMass F) (q.principalMass F) i.1

def markPrice (w : ℕ) (i : q.Mark F hu ha) := Ticket.localPrice w i.1

variable (x : q.leaf.frame.V) (g : q.MarkedService F hu ha)

theorem stamped_guards (hg : ∀ I, Compact F.degree (g (.table I,none)))
    (i : q.Mark F hu ha) (hi : i ∈ (q.runStamped F hu ha he x).requests g) :
    q.markGuard F hu ha he i := by
  rw [q.stamped_trace] at hi
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
  have hf := q.linear_fits F hu ha he x (q.readMarked F hu ha g) hg t ht
  cases t with
  | compare | probe => exact True.intro
  | table I => exact q.permit_table F he I hf
  | preliminary y => exact hf

theorem stamped_correct (hx : q.leaf.job.origin = some x)
    (hg : ∀ i ∈ (q.runStamped F hu ha he x).requests g, q.markGood F hu ha i (g i)) :
    q.Good ((q.runStamped F hu ha he x).run g) := by
  rw [q.stamped_trace] at hg
  rw [q.stamped_run]
  have hb : q.LinearBefore F hu ha he x (q.readMarked F hu ha g) := by
    intro t ht h
    have hm := hg _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
    cases t with
    | compare | probe => exact hm.1
    | table => exact hm
    | preliminary y => exact (h y rfl).elim
  refine q.linear_correct F hu ha he x _ hx hb ?_
  intro y hy hr
  have hm := hg _ (List.mem_map.mpr ⟨.preliminary y,hy,rfl⟩)
  exact (hm (q.saved_valid F hu ha he x g hb y hy) hr).1

theorem stamped_price (w : ℕ) :
    (((q.runStamped F hu ha he x).requests g).map (q.markPrice F hu ha w)).sum ≤ w := by
  rw [q.stamped_trace,List.map_map]
  exact (q.linear_budget F hu ha he x (q.readMarked F hu ha g)).price w

theorem stamped_fourth :
    (((q.runStamped F hu ha he x).requests g).map
      (fun i => (q.markMass F hu ha i : ℝ)^4)).sum ≤
        ((0 : ℕ) : ℝ)^4 + 32 * (Nat.clog 2 (Nat.card q.leaf.frame.V) : ℝ)^4 := by
  rw [q.stamped_trace,List.map_map,Nat.cast_zero]
  exact (q.linear_budget F hu ha he x (q.readMarked F hu ha g)).fourth
    (q.vectorMass F) (q.principalMass F) _ (by rw [principalMass,q.type_count])
    (q.principal_mass F)

end GI.Faithful.Ordinary.Elementary.Task
