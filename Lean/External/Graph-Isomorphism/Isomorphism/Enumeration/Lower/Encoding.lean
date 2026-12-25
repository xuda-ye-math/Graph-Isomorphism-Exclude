module

public import Isomorphism.Enumeration.Lower.Series
public import GIMachine.First.Affine.Upper.Split
public import GIMachine.Quartic.Aligned.Common.Fields
public import Isomorphism.Enumeration.Lower.Operations
public import GIMachine.First.Stage.Price

@[expose] public section

/-!
# Parsing a lower call

The current row packet is the final suffix. The endpoint count and
the two frame lengths give every preceding boundary without consulting
any proof of membership in a subgroup.
-/

namespace GI.Enumeration.Table.Lower

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Affine
open GI.RAM.Quartic.Aligned.Common GI.Graph.FirstPlans.Frame.Layers
open GI.Tables GI.Tables.Fixed

variable {r : Rates} {H : Header r}
    {α : Type} {Γ : Context α} {j : α → Case r}
    {B : ∀ i, Node (j i).image} {xs : ∀ i, (j i).Path}
    {n : α → ℕ} {ρ : ∀ i, (j i).Action (n i)} {c : ∀ i, (j i).Grid (n i)}

structure Parsed (Γ : Context α) (H : Header r) (j : α → Case r)
    (B : ∀ i, Node (j i).image) (xs : ∀ i, (j i).Path)
    {n : α → ℕ} (ρ : ∀ i, (j i).Action (n i)) (c : ∀ i, (j i).Grid (n i)) : Prop where
  header : Word Γ (fun i => H.framed (j i).hd (j i).x)
  scale : Num Γ (fun i => (j i).N)
  size : Num Γ (fun i => (j i).image.b)
  endpoints : Word Γ (fun i => (j i).endpoints (B i) (xs i))
  adjusted : Word Γ (fun i => adjustOutput (j i).x)
  table : Word Γ (fun i => (packet (j i).x.scope.base (ρ i) (c i)).encode)

theorem parse (hw : Word Γ (fun i => (j i).layer H (B i) (xs i) (ρ i) (c i))) :
    Parsed Γ H j B xs ρ c := by
  let t := fun i => (packet (j i).x.scope.base (ρ i) (c i)).encode
  let a := fun i => adjustOutput (j i).x
  let rest := fun i => Driver.frame (a i) ++ t i
  let nodes := fun i => (j i).endpoints (B i) (xs i)
  let p := fun i => Codec.nat.put (j i).image.b ++ (nodes i ++ rest i)
  let q := fun i => Codec.nat.put (j i).N ++ p i
  have hf : Word Γ (fun i => Driver.frame (H.word (j i).hd (j i).x) ++ q i) :=
    hw.congr fun _ => by rw [Driver.frame_word]; rfl
  obtain ⟨hdr, hq⟩ := Fields.split hf
  have hp : Word Γ p := (hq.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  have hb : Num Γ (fun i => (j i).image.b) := hp.headField.congr (fun _ => field_zero _ _)
  have both : Word Γ (fun i => nodes i ++ rest i) :=
    (hp.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  have hr := Upper.after_markers (fun i => visible (B i) :: xs i) hb (w := rest) both
  obtain ⟨ha, ht⟩ := Fields.split (w := a) (tail := t) hr
  exact ⟨hdr.length.put.append hdr, hq.headField.congr (fun _ => field_zero _ _), hb,
    (Restrict.before_word both hr).congr (fun _ => Restrict.before_append _ _), ha, ht⟩

theorem tagged_word {v : α → Bits} (hw : Word Γ v) (a b : Bool) :
    Word Γ (fun i => Control.tag a b (v i)) :=
  (Word.bit _ true).append ((Word.bit _ a).append ((Word.bit _ b).append hw))

theorem payload_word (hdr : Word Γ (fun i => H.framed (j i).hd (j i).x))
    (scale : Num Γ (fun i => (j i).N)) (size : Num Γ (fun i => (j i).image.b))
    (ends : Word Γ (fun i => (j i).endpoints (B i) (xs i)))
    (adj : Word Γ (fun i => adjustOutput (j i).x))
    (table : Word Γ (fun i => (packet (j i).x.scope.base (ρ i) (c i)).encode)) :
    Word Γ (fun i => (j i).input H (B i) (xs i) (ρ i) (c i)) := by
  have h₁ : Word Γ (fun i => H.input (j i).hd (j i).x (ρ i) (c i)) := hdr.append table
  have h₂ : Word Γ (fun i => (j i).layer H (B i) (xs i) (ρ i) (c i)) :=
    hdr.append (scale.put.append (size.put.append (ends.append
      ((Fields.frame_word adj).append table))))
  have count : Num Γ (fun i => (xs i).length + 1) := ends.headField.congr fun i => by
    rw [Case.endpoints, Codec.list]
    exact field_zero _ _
  refine (Word.iteEq count (Num.const _ 1) (tagged_word h₁ true false)
    (tagged_word h₂ true true)).congr ?_
  intro i
  cases xs i with
  | nil => rfl
  | cons y ys => rw [ite_eq_right (by rw [List.length_cons]; omega)]; rfl

end GI.Enumeration.Table.Lower

/-!
# Advancing a parsed lower call

Both continuations consume exactly one endpoint. The header, adjusted
packet and remaining endpoints are shared between the parent packet
and every conjugation trial. The tag for the empty suffix is computed
by the same routine.
-/

namespace GI.Enumeration.Table.Lower.Parsed

open GI.Tables GI.Tables.Fixed GI.RAM GI.RAM.Formula
open GI.RAM.First.Affine (visible)
open GI.RAM.First.Quartic.LowerOps (Data)
open GI.Graph.FirstPlans.Frame.Layers (adjustOutput packet)
open GI.Graph.FirstPlans.Frame.Layers.Enumeration.LowerOps (job)

variable {r : Rates} {H : Header r} {α : Type} {Γ : Context α}
    {j : α → Case r} {B U : ∀ i, Node (j i).image} {xs : ∀ i, (j i).Path}
    {n : α → ℕ} {ρ : ∀ i, (j i).Action (n i)} {c : ∀ i, (j i).Grid (n i)}
    (p : Parsed Γ H j B (fun i => visible (U i) :: xs i) ρ c)

include p

theorem tail :
    Word Γ (fun i => (j i).endpoints (U i) (xs i)) := by
  let C := fun i => (Codec.permutation (j i).image.b).list
  let path := fun i => visible (U i) :: xs i
  let w := fun i => (path i).flatMap (C i).put
  have len : Num Γ (fun i => (path i).length + 1) :=
    p.endpoints.headField.congr (fun _ => field_zero _ _)
  have count : Num Γ (fun i => (path i).length) :=
    (len.sub (Num.const Γ 1)).congr (fun _ => Nat.add_sub_cancel _ _)
  have both : Word Γ (fun i => (C i).put (visible (B i)) ++ w i) :=
    (p.endpoints.afterFields (Num.const _ 1)).congr (fun _ => First.Restrict.after_one _ _)
  have rest : Word Γ w := (First.Affine.Upper.skip_word p.size both).congr
    (fun _ => First.Affine.Upper.skips _ _ _)
  exact count.put.append rest

theorem next {m : α → ℕ} (σ : ∀ i, (j i).Action (m i)) (w : ∀ i, (j i).Grid (m i))
    (hw : Word Γ (fun i => (packet (j i).x.scope.base (σ i) (w i)).encode)) :
    Word Γ (fun i => (j i).input H (U i) (xs i) (σ i) (w i)) :=
  payload_word (B := U) (xs := xs) (ρ := σ) (c := w)
    p.header p.scale p.size p.tail p.adjusted hw

variable (h : ∀ i, ChiefStep (B i).group (U i).group)
    (hn : ∀ i, Nat.card (U i).group ≤ (j i).t.measure (j i).R ^ 14)

local notation "J" => fun i => job (j i) (B i) (U i) (h i) (hn i) (ρ i) (c i)

theorem data : Data Γ J :=
  Graph.FirstPlans.Frame.Layers.Enumeration.LowerOps.data j B U h hn ρ c xs
    p.scale p.size p.endpoints p.adjusted p.table

theorem parent (w : ∀ i, (j i).Grid (J i).p.count)
    (hw : Word Γ (fun i => ImposeBlock.output (j i) (w i))) :
    Word Γ (fun i => (j i).input H (U i) (xs i) (J i).p.action (w i)) :=
  p.next (fun i => (J i).p.action) w
    (Graph.FirstPlans.Frame.Layers.Enumeration.LowerOps.parent_packet (p.data h hn) w hw)

theorem conj (w : ∀ i, (j i).Grid (J i).reps.length)
    (hw : Word Γ (fun i => ImposeBlock.output (j i) (w i))) :
    Word Γ (fun i => (j i).input H (U i) (xs i) (J i).conj (w i)) :=
  p.next (fun i => (J i).conj) w
    (Graph.FirstPlans.Frame.Layers.Enumeration.LowerOps.conj_packet (p.data h hn) w hw)

end GI.Enumeration.Table.Lower.Parsed

/-!
# Recursive call prefixes

The child prefix ends immediately before the first row length.
It is available before the individual grid entries have returned.
-/

namespace GI.Enumeration.Table.Lower

open GI.Tables GI.Tables.Fixed GI.RAM GI.RAM.Formula
open GI.RAM.First.Affine (visible)
open GI.RAM.First.Affine.Control
open GI.Graph.FirstPlans.Frame.Layers (adjustOutput header)
open GI.Graph.FirstPlans.Frame.Layers.Enumeration.LowerOps (job)

variable {r : Rates}

namespace Case

variable (j : Case r) (H : Header r) (B : Node j.image) (xs : j.Path)
    {m : ℕ} (σ : j.Action m)

def childPrefix :=
  let start := header j.x.scope.base σ ++ Codec.nat.put m
  match xs with
  | [] => upper (H.framed j.hd j.x ++ start)
  | y :: ys => lower (H.framed j.hd j.x ++ (Codec.nat.put j.N ++
      (Codec.nat.put j.image.b ++ (j.endpoints B (y :: ys) ++ (Driver.frame (adjustOutput j.x) ++
        start)))))

theorem childPrefix_eq (c : j.Grid m) :
    j.childPrefix H B xs σ ++ ImposeBlock.output j c = j.input H B xs σ c := by
  have he : (header j.x.scope.base σ ++ Codec.nat.put m) ++ ImposeBlock.output j c =
      (Graph.FirstPlans.Frame.Layers.packet j.x.scope.base σ c).encode :=
    Graph.FirstPlans.Frame.Layers.Traversal.packet_eq j.x.scope.base σ c
  cases xs <;> simp only [childPrefix,input,layer,Header.input,upper,lower,tag,
    List.cons_append,List.append_assoc] <;> rw [← he,List.append_assoc]

end Case

namespace Parsed

variable {H : Header r} {α : Type} {Γ : Context α}
    {j : α → Case r} {B U : ∀ i, Node (j i).image} {xs : ∀ i, (j i).Path}
    {n : α → ℕ} {ρ : ∀ i, (j i).Action (n i)} {c : ∀ i, (j i).Grid (n i)}
    (p : Parsed Γ H j B (fun i => visible (U i) :: xs i) ρ c)

include p

theorem childPrefix {m : α → ℕ} (σ : ∀ i, (j i).Action (m i))
    (hh : Word Γ (fun i => Graph.FirstPlans.Frame.Layers.header (j i).x.scope.base (σ i))) (hm : Num Γ m) :
    Word Γ (fun i => (j i).childPrefix H (U i) (xs i) (σ i)) := by
  have start := hh.append hm.put
  have base := p.header.append start
  have step := p.header.append (p.scale.put.append (p.size.put.append
    (p.tail.append ((RAM.Quartic.Aligned.Common.Fields.frame_word p.adjusted).append start))))
  have count : Num Γ (fun i => (xs i).length + 1) :=
    p.tail.headField.congr (fun _ => field_zero _ _)
  refine (Word.iteEq count (Num.const _ 1) (tagged_word base true false)
    (tagged_word step true true)).congr ?_
  intro i
  cases xs i with
  | nil => rfl
  | cons y ys => rw [ite_eq_right (by rw [List.length_cons]; omega)]; rfl

variable (h : ∀ i, ChiefStep (B i).group (U i).group)
    (hn : ∀ i, Nat.card (U i).group ≤ (j i).t.measure (j i).R ^ 14)

local notation "J" => fun i => job (j i) (B i) (U i) (h i) (hn i) (ρ i) (c i)

theorem parentPrefix :
    Word Γ (fun i => (j i).childPrefix H (U i) (xs i) (J i).p.action) :=
  p.childPrefix (fun i => (J i).p.action) (p.data h hn).parentHeader (p.data h hn).parents

theorem conjPrefix :
    Word Γ (fun i => (j i).childPrefix H (U i) (xs i) (J i).conj) :=
  p.childPrefix (fun i => (J i).conj) (p.data h hn).conjHeader (p.data h hn).count

end Parsed

end GI.Enumeration.Table.Lower

/-!
# The local transitive calculation in a listed action

Every orbit starts with its distinguished row numbered zero. Its
header is the one shared by the entire upper traversal. The two
private stacks and the saved original packet survive each call.
-/

namespace GI.Enumeration.Table

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine
open GI.RAM GI.RAM.First.Sweep GI.Tables
open GI.Tables.Fixed.Enumeration.Labels (rows policy kernel)

structure SingleBlock (deg k : ℕ) {r : Rates} (H : Header r) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ (main : GI.CFSG.Factors) d (hd : 5 ≤ d) (w : Graph.Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (g : Replies w h hf (Fixed.Enumeration.innerRates r d)),
    (∀ q : (Fixed.Enumeration.innerRates r d).Request (base w h hf) (w.firstTable h hf),
      q.val.Good w.p (g q)) →
    ∀ x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10, x.Valid →
      let z := (Fixed.Enumeration.prepare r (Fixed.task x).image).z
      ∀ {n : ℕ} (ρ : RightAction x.acting (Fin n))
        (hb : z.base.group.comap (Fixed.task x).projection.project ≤ ρ.toPerm.ker)
        (c : Cells x.acting n) (hn : 1 ≤ n), (∀ j, ∃ u, ρ.act ⟨0,hn⟩ u = j) →
        n ≤ ((w.firstTable h hf).measure (base w h hf)) ^ 4 → SmallCells w.p c →
        let D := Label.Orbit.transitive (Fixed.Power.scope x.scope (w.firstTable h hf) 13)
          (Fixed.Enumeration.baseRates r d) (w.firstTable h hf) (by omega) ρ ⟨0,hn⟩
          (rows hd z) (policy hd z (Fixed.task x).projection main)
          ((kernel hd z (Fixed.task x).projection).le.trans hb) c
        ∀ s, (localPort (deg + 18)).prepared d s → s.reg (30 + deg) = Orbits.bits w h hf →
          s.reg (42 + deg) = (adjustInput x).reverse →
          LocalRun (port k w h hf g) code (s.set 0 (H.input hd x ρ c))
            (s.set 0 (AdjustedBlock.answer x (D.run g))) (D.requests g)
            (A * (Layers.Enumeration.reserve x) ^ b)

end GI.Enumeration.Table

/-!
# Uniform size bounds for the upper sweep

Bound the internally enlarged packet by the original reserve. The
same polynomial covers every new row table used by the traversal,
including tables with no compatible entries.
-/

namespace GI.Enumeration.Table.Upper

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.Formula GI.Tables

def cap (N : ℕ) := ((16+N)^210)^4 + 1

theorem cap_poly : Poly cap :=
  (First.Stage.power (First.Stage.power ((Poly.const 16).add Poly.input) 210) 4).add
    (Poly.const 1)

variable {r : Rates} (H : Header r) (j : Lower.Case r) {n : ℕ}

def inputCap (N : ℕ) := 2 * (H.A * N ^ H.b) + 1 + (cap N)^14

theorem input_poly : Poly (inputCap H) :=
  ((((Poly.const 2).mul ((Poly.const H.A).mul (First.Stage.power Poly.input H.b))).add
    (Poly.const 1)).add (First.Stage.power cap_poly 14))

theorem rows (hn : n ≤ j.size ^ 4) : n+1 ≤ cap j.N := by
  have hs := Fixed.Power.size j.R j.t 13
  rw [Fixed.Power.polynomial,Bound.Monomial.eval,pow_zero,one_mul] at hs
  exact Nat.add_le_add_right
    (hn.trans (Nat.pow_le_pow_left (hs.trans (Nat.pow_le_pow_left j.bound _)) 4)) _

theorem original : j.t.measure j.R ≤ cap j.N :=
  j.bound.trans (((Nat.le_self_pow (by decide : (210 : ℕ) ≠ 0) _).trans
    (Nat.le_self_pow (by decide : (4 : ℕ) ≠ 0) _)).trans (Nat.le_succ _))

theorem bits : (Orbits.bits j.w j.h j.hf).length + 2 + j.d ≤ cap j.N := by
  have h : (Orbits.bits j.w j.h j.hf).length + 2 + j.d ≤ 16 + j.N := by
    unfold Lower.Case.N Layers.Enumeration.reserve Orbits.bits
    omega
  exact h.trans (((Nat.le_self_pow (by decide : (210 : ℕ) ≠ 0) _).trans
    (Nat.le_self_pow (by decide : (4 : ℕ) ≠ 0) _)).trans (Nat.le_succ _))

theorem degree : j.w.p + 1 ≤ cap j.N := by
  have h := j.t.header j.R
  have ht := original j
  omega

theorem square : j.w.p ^ 2 ≤ cap j.N := by
  have h := j.t.header j.R
  have h₁ := j.bound
  have hp : j.w.p ≤ 16+j.N := by omega
  exact ((Nat.pow_le_pow_left hp 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 210))).trans
    ((Nat.le_self_pow (by decide : (4 : ℕ) ≠ 0) _).trans (Nat.le_succ _))

theorem input (ρ : j.Action n) (c : j.Grid n) (hn : n ≤ j.size ^ 4) (hc : SmallCells j.w.p c) :
    (H.input j.hd j.x ρ c).length ≤ inputCap H j.N := by
  have hl : (H.word j.hd j.x).length ≤ H.A * j.N ^ H.b := H.length j.hd j.x j.hx
  have hu := (j.t.min_measure j.R).trans (original j)
  have he : 16 + (packet j.x.scope.base ρ c).encode.length ≤ cap j.N ^ 14 := by
    apply Size.packet _ hu (degree j) (rows j hn)
    · change (columns _ _).length ≤ _
      rw [columns,List.length_map]
      exact j.x.scope.length.trans (square j)
    intro i y a ha
    change ((c i y).map (GeneratorCoset.project _)) = some a at ha
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp ha
    change (z.generators.map _).length ≤ _
    rw [List.length_map]
    exact ((hc i y z hz).trans (square j)).trans (Nat.le_self_pow (by decide) _)
  rw [Header.input,Header.framed,List.length_append,List.length_append,Codec.nat_length,inputCap]
  exact Nat.add_le_add (by omega) ((Nat.le_add_left _ _).trans he)

end GI.Enumeration.Table.Upper

/-!
# One polynomial allowance for a lower call and its return

The size parameter contains the original reserve and the exact length
of the initial traversal record. The fit condition controls the suffix
of the chief series. No bound on the number of abstract tree nodes or
the order of the ambient group is used.
-/

namespace GI.Enumeration.Table.Lower.Case

open GI.Graph.FirstPlans.Frame.Layers GI.RAM GI.RAM.Formula
open GI.Tables GI.Tables.Fixed

variable {r : Rates} (H : Header r)

def budget (M : ℕ) := Upper.inputCap H M + (Upper.cap M + 1)^5 + (6 * M + 32)

theorem budget_poly : Poly (budget H) :=
  ((Upper.input_poly H).add (First.Stage.power (Upper.cap_poly.add (Poly.const 1)) 5)).add
    (((Poly.const 6).mul Poly.input).add (Poly.const 32))

theorem budget_bound :
    ∃ A b : ℕ, ∀ M, 1 ≤ M → budget H M ≤ A * M ^ b := by
  obtain ⟨a,b,h⟩ := budget_poly H
  refine ⟨a * 2 ^ b, b, fun m hm => (h m).trans ?_⟩
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

variable (j : Case r) {n : ℕ}

theorem reserve_le : j.N ≤ j.M := by unfold M; omega

theorem M_pos : 1 ≤ j.M := j.nonzero.trans_le j.reserve_le

theorem M_le : j.M ≤ budget H j.M := by unfold budget; omega

private theorem cap_le : Upper.cap j.N ≤ Upper.cap j.M := by
  have := j.reserve_le
  unfold Upper.cap
  gcongr

theorem answer_length (z : Answer j.x.acting) (hz : Compact j.w.p z) :
    (j.answer z).length + 1 ≤ budget H j.M := by
  have h : (j.answer z).length ≤ (j.w.p + 2)^5 :=
    First.Meet.tag_length _ (First.Meet.projected_compact j.x.scope.base.action z hz)
  have hp := (Upper.degree j).trans (cap_le j)
  have he := h.trans (Nat.pow_le_pow_left (by omega : j.w.p + 2 ≤ Upper.cap j.M + 1) 5)
  unfold budget
  omega

private theorem header_input (ρ : j.Action n) (c : j.Grid n) (hn : n ≤ j.size ^ 4)
    (hc : SmallCells j.w.p c) :
    (H.input j.hd j.x ρ c).length ≤ Upper.inputCap H j.M := by
  refine (Upper.input H j ρ c hn hc).trans ?_
  have hh := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left H.A (Nat.pow_le_pow_left j.reserve_le H.b))
  exact Nat.add_le_add (Nat.add_le_add_right hh 1) (Nat.pow_le_pow_left (cap_le j) 14)

private theorem layer_room (B : Node j.image) (xs : j.Path) (ρ : j.Action n) (c : j.Grid n)
    (fit : j.Fits B xs) (hn : n ≤ j.size ^ 4) (hc : SmallCells j.w.p c) :
    (j.layer H B xs ρ c).length + 4 ≤ budget H j.M := by
  have hu := header_input H j ρ c hn hc
  have hx : (adjustOutput j.x).length ≤ j.N := by unfold N GI.Graph.FirstPlans.Frame.Layers.Enumeration.reserve; omega
  have hb := j.rows.trans j.bound
  have hm := j.reserve_le
  have hs : (j.endpoints B xs).length ≤ j.M := by unfold Fits at fit; unfold M; omega
  rw [Header.input, List.length_append] at hu
  simp only [layer, Driver.frame_word, List.length_append, Codec.nat_length, budget]
  omega

theorem layer_length (B : Node j.image) (xs : j.Path) (ρ : j.Action n) (c : j.Grid n)
    (fit : j.Fits B xs) (hn : n ≤ j.size ^ 4) (hc : SmallCells j.w.p c) :
    (j.layer H B xs ρ c).length + 1 ≤ budget H j.M :=
  (Nat.add_le_add_left (by decide : 1 ≤ 4) _).trans (layer_room H j B xs ρ c fit hn hc)

theorem input_length (B : Node j.image) (xs : j.Path) (ρ : j.Action n) (c : j.Grid n)
    (fit : j.Fits B xs) (hn : n ≤ j.size ^ 4) (hc : SmallCells j.w.p c) :
    (j.input H B xs ρ c).length + 1 ≤ budget H j.M := by
  cases xs with
  | nil =>
    have hu := header_input H j ρ c hn hc
    change (H.input j.hd j.x ρ c).length + 4 ≤ _
    unfold budget
    omega
  | cons y ys => exact layer_room H j B (y :: ys) ρ c fit hn hc

end GI.Enumeration.Table.Lower.Case
