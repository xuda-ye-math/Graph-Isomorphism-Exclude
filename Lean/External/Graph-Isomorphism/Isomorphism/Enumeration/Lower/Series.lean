module

public import Isomorphism.Enumeration.Radical.Header
public import Isomorphism.Enumeration.Tables.Service
public import Isomorphism.First.Caller.Affine.Rebase
public import GIMachine.First.Quartic.Lower.Control

@[expose] public section

/-!
# Calling the solver above the radical

All calls made during one prepared traversal share one framed header.
Only the row action and the grid change at a call. The logged commands
use the wider presentation inside traversal and the original base on
the physical request port.
-/

namespace GI.Enumeration.Table

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine
open GI.RAM GI.RAM.First.Sweep GI.Tables

structure Header (r : Rates) where
  word : ∀ {G : Type} [Group G] {d s : ℕ} {R : Faithful.Numbered d s G} {t : Tables.Input G},
    5 ≤ d → Tables.Residual R t 10 → Bits
  A : ℕ
  b : ℕ
  length : ∀ {G : Type} [Group G] {d s : ℕ} {R : Faithful.Numbered d s G} {t : Tables.Input G}
    (hd : 5 ≤ d) (x : Tables.Residual R t 10), x.Valid →
    (word hd x).length ≤ A * (Layers.Enumeration.reserve x) ^ b

namespace Header

variable {r : Rates} (H : Header r) {G : Type} [Group G] {d s n : ℕ}
    {R : Faithful.Numbered d s G} {t : Tables.Input G} (hd : 5 ≤ d) (x : Tables.Residual R t 10)

def framed := Codec.nat.put (H.word hd x).length ++ H.word hd x

def input (ρ : RightAction x.acting (Fin n)) (c : Cells x.acting n) :=
  H.framed hd x ++ (packet x.scope.base ρ c).encode

end Header

structure UpperBlock (deg k : ℕ) {r : Rates} (H : Header r) where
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
        (c : Cells x.acting n), 1 ≤ n → n ≤ ((w.firstTable h hf).measure (base w h hf)) ^ 4 →
        SmallCells w.p c →
        let D := Fixed.Enumeration.upper main (x := (Fixed.task x).image)
          (Fixed.task x).projection (Fixed.Power.scope x.scope (w.firstTable h hf) 13)
          (Fixed.Enumeration.baseRates r d) (w.firstTable h hf) hd z ρ hb c
        ∀ s, (localPort (deg + 14)).prepared d s → s.reg (30 + deg) = Orbits.bits w h hf →
          s.reg (42 + deg) = (adjustInput x).reverse →
          LocalRun (port k w h hf g) code (s.set 0 (H.input hd x ρ c))
            (s.set 0 (AdjustedBlock.answer x (D.run g))) (D.requests g)
            (A * (Layers.Enumeration.reserve x) ^ b)

end GI.Enumeration.Table

/-!
# Calls of the lower series

A row call retains its adjusted input, the visible chief endpoints still
to be traversed, and the upper solver's constant header. Its own row
packet can change at each step. The original graph packet and saved
alignment survive on the same registers throughout the calculation.
-/

namespace GI.Enumeration.Table.Lower

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine
open GI.RAM GI.RAM.First.Affine GI.Tables GI.Tables.Fixed

/-- The classification proof certifies the label policy. It has no field in the bit packet. -/
structure Case (r : Rates) where
  main : GI.CFSG.Factors
  d : ℕ
  hd : 5 ≤ d
  w : Graph.Payload
  h : GammaHat d w.baseGroup
  hf : w.FaithfulFirst
  x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10
  hx : x.Valid
  g : Primitive.Affine.Replies w h hf (Fixed.Enumeration.innerRates r d)
  valid : ∀ q : (Fixed.Enumeration.innerRates r d).Request (base w h hf) (w.firstTable h hf),
    q.val.Good w.p (g q)

namespace Case

variable {r : Rates} (j : Case r)

abbrev R := j.w.firstBase j.h j.hf
abbrev t := j.w.firstTable j.h j.hf
abbrev extended := base j.w j.h j.hf
abbrev image := (task j.x).image
abbrev proj := (task j.x).projection
abbrev scope := Power.scope j.x.scope j.t 13
abbrev prepared := Fixed.Enumeration.prepare r j.image
abbrev z := j.prepared.z
abbrev N := Layers.Enumeration.reserve j.x
abbrev size := j.t.measure j.extended
abbrev Inner := Fixed.Enumeration.innerRates r j.d
abbrev At (B : Node j.image) := Prefix.At (x := j.image) j.proj j.extended j.Inner j.t B
abbrev Grid (n : ℕ) := Cells j.x.acting n
abbrev Action (n : ℕ) := RightAction j.x.acting (Fin n)
abbrev Gate (B : Node j.image) {n : ℕ} (ρ : j.Action n) :=
  B.group.comap j.proj.project ≤ ρ.toPerm.ker
abbrev answer := AdjustedBlock.answer j.x
abbrev port (k : ℕ) := Primitive.Affine.port k j.w j.h j.hf j.g
abbrev Path := List (List (Equiv.Perm (Fin j.image.b)))
abbrev High : j.At j.z.base :=
  Fixed.Enumeration.upper j.main (x := j.image) j.proj j.scope (Fixed.Enumeration.baseRates r j.d)
    j.t j.hd j.z

def Ready (deg : ℕ) (s : State) : Prop :=
  (localPort (deg + 14)).prepared j.d s ∧
    s.reg (30 + deg) = Orbits.bits j.w j.h j.hf ∧
    s.reg (42 + deg) = (adjustInput j.x).reverse

theorem nonzero : 0 < j.N := by unfold N Layers.Enumeration.reserve; omega

theorem rows : j.image.b ≤ j.t.measure j.R := (task j.x).rows

theorem small : Nat.card j.z.base.group ≤ j.t.measure j.R ^ 14 :=
  j.z.toState.small_uniform.trans (Nat.pow_le_pow_left j.rows 14)

theorem enlarged : j.t.measure j.R ^ 14 ≤ j.size := Power.enlarged j.R j.t 13

theorem bound : j.t.measure j.R ≤ 16 + j.N := by
  unfold N Layers.Enumeration.reserve Tables.Input.measure R t
  omega

variable {j} {deg : ℕ} {s : State}

theorem Ready.start (hs : (localPort (deg + 13)).prepared j.d s)
    (ht : s.reg (30 + deg) = Orbits.bits j.w j.h j.hf)
    (hw : s.reg (42 + deg) = (adjustInput j.x).reverse) :
    j.Ready deg s ∧ s.reg (Control.stack deg) = [] :=
  ⟨⟨⟨fun i hi => hs.1 i (by omega), hs.2⟩, ht, hw⟩,
    hs.1 _ (.inr (by unfold Control.stack; omega))⟩

theorem Ready.bank (hs : j.Ready deg s) (xs : Bits) :
    j.Ready deg (Control.bank deg s xs) := by
  refine ⟨⟨fun i hi => ?_, ?_⟩, ?_, ?_⟩
  · rw [Control.bank, State.set_other _ (show i ≠ Control.stack deg by unfold Control.stack; omega)]
    exact hs.1.1 i hi
  · change (Control.bank deg s xs).reg 26 = _
    rw [Control.bank, State.set_other _ (show 26 ≠ Control.stack deg by unfold Control.stack; omega)]
    exact hs.1.2
  · rw [Control.bank, State.set_other _
      (show 30 + deg ≠ Control.stack deg by unfold Control.stack; omega)]
    exact hs.2.1
  rw [Control.bank, State.set_other _
    (show 42 + deg ≠ Control.stack deg by unfold Control.stack; omega)]
  exact hs.2.2

end Case

end GI.Enumeration.Table.Lower

/-!
# One control loop for a recorded chief series

The lower endpoint and all remaining upper endpoints are one counted
list. Removing its first element offers the next layer to a recursive
call. At the last endpoint the tag sends the packet straight to the
upper solver. The empty interval therefore needs no special machine.
-/

namespace GI.Enumeration.Table.Lower

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Affine GI.Tables GI.Tables.Fixed

namespace Case

variable {r : Rates} (j : Case r) (H : Header r)

abbrev initial := Layers.Enumeration.prepared j.x r
abbrev M := j.N + j.initial.length + 2

def endpoints (B : Node j.image) (xs : j.Path) :=
  (Codec.permutation j.image.b).list.list.put (visible B :: xs)

def Fits (B : Node j.image) (xs : j.Path) :=
  (j.endpoints B xs).length ≤ j.initial.length + 2

variable {j} {B U : Node j.image} {xs : j.Path}

theorem Fits.tail (h : j.Fits B (visible U :: xs)) : j.Fits U xs := by
  simp only [Fits, endpoints, Codec.list, List.length_cons, List.length_append,
    Codec.nat_length, List.flatMap_cons] at h ⊢
  omega

variable (j) (B : Node j.image) (xs : j.Path) {n : ℕ} (ρ : j.Action n) (c : j.Grid n)

def layer :=
  H.framed j.hd j.x ++ (Codec.nat.put j.N ++ (Codec.nat.put j.image.b ++
    (j.endpoints B xs ++ (Driver.frame (adjustOutput j.x) ++ (packet j.x.scope.base ρ c).encode))))

def input := match xs with
  | [] => Control.upper (H.input j.hd j.x ρ c)
  | y :: ys => Control.lower (j.layer H B (y :: ys) ρ c)

variable {j B xs} {deg k : ℕ}

def Executes (deg k : ℕ) (H : Header r) (C : Control.Code) (F : ℕ)
    (j : Case r) (B : Node j.image) (xs : j.Path) (D : j.At B) : Prop :=
  ∀ {n : ℕ} (ρ : j.Action n) (hb : j.Gate B ρ) (c : j.Grid n),
    1 ≤ n → n ≤ j.size ^ 4 → SmallCells j.w.p c →
    ∀ s, j.Ready deg s →
      Control.Moves deg C (j.port k) (s.set 0 (j.input H B xs ρ c))
        (s.set 0 (Control.back (j.answer ((D ρ hb c).run j.g)))) ((D ρ hb c).requests j.g)
        (F * ((D ρ hb c).localCost j.g + 1))

variable {H}

private theorem upper_entry {Q : Type} {P : Q → State → State → Prop}
    {s : State} {qs : List Q} {a f : ℕ} {w z : Bits} {b : Block} {C : Control.Code}
    (high : C.high = b) (fee : 15 + a ≤ f) (m : ℕ)
    (run : First.Sweep.LocalRun P b (s.set 0 w) (s.set 0 z) qs a) :
    Control.Moves deg C P (s.set 0 (Control.upper w))
      (s.set 0 (Control.back z)) qs (f * (m + 1)) := by
  subst b
  intro _ _ _ next
  exact First.Listed.Segment.mono
    (Control.upper_run (deg := deg) (c := C) w z run)
    (fee.trans (Nat.le_mul_of_pos_right f (Nat.succ_pos m))) next

theorem top (j : Case r) (U : UpperBlock deg k H) (C : Control.Code) (high : C.high = U.code)
    {F : ℕ} (cost : 15 + U.A * j.N ^ U.b ≤ F) :
    j.Executes deg k H C F j.z.base [] j.High := by
  simp only [Executes, input, High, z, prepared, image, Gate, proj, scope, t, answer, port,
    Action, Grid]
  intro n ρ hb c hn hm hc s hs _ _ _ next
  exact upper_entry (deg := deg) (P := j.port k) high cost _
    (U.run j.main j.d j.hd j.w j.h j.hf j.g j.valid j.x j.hx ρ hb c hn hm hc s hs.1 hs.2.1 hs.2.2) next

theorem fit_initial (j : Case r) :
    j.Fits (Node.bot j.image)
      (match j.prepared.path with
       | .empty _ => []
       | .nonempty p => chain p) := by
  have h : (First.Enumeration.series j.prepared.path).length ≤ j.initial.length := by
    simp only [initial, Layers.Enumeration.prepared, First.Enumeration.description,
      List.length_append, prepared, image]
    omega
  unfold Fits endpoints
  generalize j.prepared.path = p at h ⊢
  cases p with
  | empty _ =>
    change 3 ≤ _
    change 1 ≤ _ at h
    omega
  | nonempty p =>
    simp only [First.Enumeration.series, series, Codec.list, List.length_append, Codec.nat_length,
      List.flatMap_cons, List.length_cons, visible, Node.bot, List.map_nil, List.flatMap_nil,
      List.length_nil] at h ⊢
    omega

end Case

end GI.Enumeration.Table.Lower

/-!
# Composition of lower chief stages

The controller is a single fixed loop. Induction on the abstract
refinement proves its behavior using just the flat list of endpoints.
At a join the low and high subtrees concatenate their lists exactly.
The same local cost multiplier is used for every recursive call.
-/

namespace GI.Enumeration.Table.Lower

open GI.RAM GI.RAM.First.Affine GI.Tables GI.Tables.Fixed

namespace Case

variable {r : Rates} (j : Case r) {B U : Node j.image}

def descend (T : Prefix B U) (hu : Group.IsSolvable U.group) (D : j.At U) : j.At B :=
  Fixed.Quartic.lower (x := j.image) j.proj j.scope j.t
    ((by decide : 1 ≤ 5).trans j.hd) T hu D

def Short (D : j.At U) := Fixed.Compressed j.t j.g D

theorem short_descend (T : Prefix B U) (hu : Group.IsSolvable U.group)
    (D : j.At U) (hs : j.Short D) : j.Short (j.descend T hu D) :=
  Fixed.Quartic.lower_compact (x := j.image) j.proj j.scope j.t
    ((by decide : 1 ≤ 5).trans j.hd) T hu D j.g hs

def path (p : Fixed.Enumeration.Interval j.image U) : j.Path :=
  match p with
  | .empty _ => []
  | .nonempty T => chain T

end Case

structure Stage (deg k : ℕ) {r : Rates} (H : Header r) where
  low : Block
  next : Block
  A : ℕ
  b : ℕ
  run : ∀ (C : Control.Code), C.low = low → C.next = next →
    ∀ (j : Case r) {B U : Node j.image} (h : ChiefStep B.group U.group)
      (hu : Group.IsSolvable U.group), Nat.card U.group ≤ j.t.measure j.R ^ 14 →
    ∀ (xs : j.Path) (D : j.At U) (F : ℕ), A * j.M ^ b ≤ F →
      j.Fits B (visible U :: xs) → j.Short D →
      j.Executes deg k H C F U xs D →
      j.Executes deg k H C F B (visible U :: xs) (j.descend (.one h) hu D)

namespace Stage

variable {deg k : ℕ} {r : Rates} {H : Header r} (P : Stage deg k H) (V : UpperBlock deg k H)

def code : Control.Code := ⟨P.low, V.code, P.next⟩

variable (j : Case r) {B U : Node j.image} {F : ℕ}

theorem series_run (T : Prefix B U) (hu : Group.IsSolvable U.group)
    (hs : Nat.card U.group ≤ j.t.measure j.R ^ 14)
    (xs : j.Path) (D : j.At U) (cost : P.A * j.M ^ P.b ≤ F)
    (fit : j.Fits B (chain T ++ xs)) (short : j.Short D)
    (tail : j.Executes deg k H (P.code V) F U xs D) :
    j.Executes deg k H (P.code V) F B (chain T ++ xs) (j.descend T hu D) := by
  induction T generalizing xs with
  | one h => exact P.run (P.code V) rfl rfl j h hu hs xs D F cost fit short tail
  | @join B W U low high il ih =>
    have hw : Group.IsSolvable W.group :=
      Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective high.strict.le)
    rw [chain, List.append_assoc] at fit ⊢
    have rest : j.Fits W (chain high ++ xs) := by
      have advance {B W : Node j.image} (T : Prefix B W) (ys : j.Path) :
          j.Fits B (chain T ++ ys) → j.Fits W ys := by
        clear * - T
        induction T generalizing ys with
        | one _ => exact fun h => h.tail
        | join _ _ hl hh =>
          rw [chain, List.append_assoc]
          exact fun h => hh _ (hl _ h)
      exact advance low _ fit
    intro n ρ hb c hn hm hc s ready _ _ _ next
    exact il hw ((Subgroup.card_le_of_le high.strict.le).trans hs) _ (j.descend high hu D)
      fit (j.short_descend high hu D short) (ih hu hs xs D rest short tail)
      ρ hb c hn hm hc s ready next

theorem interval (z : Radical.Done j.image (Fixed.Enumeration.exponent j.d))
    (p : Fixed.Enumeration.Interval j.image z.base)
    (hs : Nat.card z.base.group ≤ j.t.measure j.R ^ 14) (cost : P.A * j.M ^ P.b ≤ F)
    (fit : j.Fits (Node.bot j.image) (j.path p))
    (top : j.Executes deg k H (P.code V) F z.base []
      (Fixed.Enumeration.upper j.main (x := j.image) j.proj j.scope (Fixed.Enumeration.baseRates r j.d)
        j.t j.hd z)) :
    j.Executes deg k H (P.code V) F (Node.bot j.image) (j.path p)
      (Fixed.Enumeration.assemble j.main (x := j.image) j.proj j.scope (Fixed.Enumeration.baseRates r j.d)
        j.t j.hd z p) := by
  cases p with
  | empty h =>
    intro n ρ hb c hn hm hc s ready _ _ _ next
    exact top ρ ((Subgroup.comap_mono h).trans hb) c hn hm hc s ready next
  | nonempty T =>
    change j.Fits _ (chain T) at fit
    let D : j.At z.base := Fixed.Enumeration.upper j.main (x := j.image) j.proj j.scope
      (Fixed.Enumeration.baseRates r j.d) j.t j.hd z
    have short : j.Short D := Fixed.Enumeration.upper_compact j.main (x := j.image) j.proj j.scope
      (Fixed.Enumeration.baseRates r j.d) j.t j.hd z j.g
    have run : j.Executes deg k H (P.code V) F (Node.bot j.image) (chain T ++ [])
        (j.descend T z.solvable D) :=
      P.series_run V j T z.solvable hs [] D cost
        (by rw [List.append_nil]; exact fit) short top
    rw [List.append_nil] at run
    intro n ρ hb c hn hm hc s ready _ _ _ next
    exact run ρ hb c hn hm hc s ready next

end Stage

end GI.Enumeration.Table.Lower
