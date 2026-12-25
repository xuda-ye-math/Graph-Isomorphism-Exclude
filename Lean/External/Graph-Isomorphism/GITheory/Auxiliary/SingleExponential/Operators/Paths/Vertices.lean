module

public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Bridge
public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Distance
public import GITheory.Auxiliary.SingleExponential.Components.Aggregate.Endpoint
public import GITheory.Auxiliary.SingleExponential.Components.Individual

@[expose] public section

/-!
# The bipartite network of primitive central idempotents

Vertices are the disjoint union of the left and right centers indexed by
`Hand`. Nonzero rectangles give the edges, with `bridge` forward from
left to right and its reverse in the opposite direction. Simultaneous
correction equations are equivalent to passing the full comparison.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths

open GI.Auxiliary.Residue Components Endpoints Ideals Aggregate

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]

abbrev Vertex (P R : Family F G W) := (d : Hand) × (vertex P R d).Center

def vertexEquiv (P R : Family F G W) : Vertex P R ≃ R.Center ⊕ P.Center where
  toFun
    | ⟨.left, f⟩ => .inl f
    | ⟨.right, e⟩ => .inr e
  invFun
    | .inl f => ⟨.left, f⟩
    | .inr e => ⟨.right, e⟩
  left_inv
    | ⟨.left, _⟩ => rfl
    | ⟨.right, _⟩ => rfl
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl

def vertexSide {P R : Family F G W} (i : Vertex P R) : Bool :=
  match i.1 with
  | .left => false
  | .right => true

def vertexAdj (P R : Family F G W) (x : W) : Vertex P R → Vertex P R → Prop
  | ⟨.left, f⟩, ⟨.right, e⟩ => cut P R (f, e) x ≠ 0
  | ⟨.right, e⟩, ⟨.left, f⟩ => cut P R (f, e) x ≠ 0
  | _, _ => False

variable [Finite W]

theorem finite_vertex (P R : Family F G W) : Finite (Vertex P R) :=
  Finite.of_equiv _ (vertexEquiv P R).symm

def vertexAction (P R : Family F G W) : RightAction G (Vertex P R) where
  act i g := ⟨i.1, (vertex P R i.1).labels.act i.2 g⟩
  act_one i := Sigma.ext rfl (heq_of_eq ((vertex P R i.1).labels.act_one i.2))
  act_mul i g h := Sigma.ext rfl (heq_of_eq ((vertex P R i.1).labels.act_mul i.2 g h))

def vertexMotion (P R : Family F G W) :
    Motion F (vertexAction P R) (fun i => Corner i.2) where
  pull {i j g} p := by
    rcases i with ⟨d, c⟩
    rcases j with ⟨d', c'⟩
    cases congrArg Sigma.fst p
    exact (vertex P R d).motion.pull (eq_of_heq (Sigma.mk.inj p).2)
  twist {i j k g h} p q := by
    rcases i with ⟨d, c⟩
    rcases j with ⟨d', c'⟩
    rcases k with ⟨d'', c''⟩
    cases congrArg Sigma.fst p
    cases congrArg Sigma.fst q
    exact (vertex P R d).motion.twist
      (eq_of_heq (Sigma.mk.inj p).2) (eq_of_heq (Sigma.mk.inj q).2)
  unit i := (vertex P R i.1).motion.unit i.2
  pull_comp {i j k g h} p q a := by
    rcases i with ⟨d, c⟩
    rcases j with ⟨d', c'⟩
    rcases k with ⟨d'', c''⟩
    cases congrArg Sigma.fst p
    cases congrArg Sigma.fst q
    exact (vertex P R d).motion.pull_comp
      (eq_of_heq (Sigma.mk.inj p).2) (eq_of_heq (Sigma.mk.inj q).2) a
  cocycle {i j k l g h t} p q r := by
    rcases i with ⟨d, c⟩
    rcases j with ⟨d', c'⟩
    rcases k with ⟨d'', c''⟩
    rcases l with ⟨d''', c'''⟩
    cases congrArg Sigma.fst p
    cases congrArg Sigma.fst q
    cases congrArg Sigma.fst r
    exact (vertex P R d).motion.cocycle
      (eq_of_heq (Sigma.mk.inj p).2) (eq_of_heq (Sigma.mk.inj q).2)
      (eq_of_heq (Sigma.mk.inj r).2)
  identity i := by
    rcases i with ⟨d, c⟩
    exact (vertex P R d).motion.identity c

section Network

variable {P R : Family F G W} {x y : W}
    [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff]
    (full : Full P R x) (w : Witnesses P R x y)

def network : Network F G (Vertex P R) (fun i => Corner i.2) where
  ρ := vertexAction P R
  M := vertexMotion P R
  side := vertexSide
  fixed _ _ := rfl
  adj := vertexAdj P R x
  flip {i j} h := by
    rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩ <;> exact h
  cross {i j} h := by
    rcases i with ⟨_ | _, _⟩ <;> rcases j with ⟨_ | _, _⟩
    · exact False.elim h
    · simp [vertexSide]
    · simp [vertexSide]
    · exact False.elim h
  shift {i j} h g := by
    rcases i with ⟨_ | _, f⟩ <;> rcases j with ⟨_ | _, e⟩
    · exact False.elim h
    · exact mt (w.source (e, f) g).zero_iff.mpr h
    · exact mt (w.source (f, e) g).zero_iff.mpr h
    · exact False.elim h
  arc {i j} h := by
    rcases i with ⟨_ | _, f⟩ <;> rcases j with ⟨_ | _, e⟩
    · exact False.elim h
    · exact (bridge full h w).symm
    · exact bridge full h w
    · exact False.elim h
  reverse {i j} h := by
    rcases i with ⟨_ | _, f⟩ <;> rcases j with ⟨_ | _, e⟩
    · exact False.elim h
    · exact (Arc.symm_symm _).symm
    · rfl
    · exact False.elim h
  one {i j} h := by
    rcases i with ⟨_ | _, f⟩ <;> rcases j with ⟨_ | _, e⟩
    · exact False.elim h
    · change (bridge full h w).symm.out false 1 (P.motion.unit f) = R.motion.unit e
      rw [← bridge_one full h w, Arc.symm_out]
    · exact bridge_one full h w
    · exact False.elim h
  law {i j} h g := by
    rcases i with ⟨_ | _, f⟩ <;> rcases j with ⟨_ | _, e⟩
    · exact False.elim h
    · exact (bridge_law full h w g (mt (w.source (e, f) g).zero_iff.mpr h)).symm
    · exact bridge_law full h w g (mt (w.source (f, e) g).zero_iff.mpr h)
    · exact False.elim h

def corrections {g : G} {p r : Wˣ} (hp : P.allows g p) (hr : R.allows g r) :
    ∀ i : Vertex P R, (Corner i.2)ˣ
  | ⟨.right, e⟩ => P.correction e hp
  | ⟨.left, f⟩ => R.correction f hr

omit [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff] in
theorem corrections_eq {g : G} {p r : Wˣ} (h : Pass P R x y g p r) (i : Vertex P R) :
    corrections h.right h.left i = (vertex P R i.1).correction i.2 (allowed i.1 h) := by
  rcases i with ⟨_ | _, _⟩ <;> rfl

omit [Finite W] [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff] in
private theorem list_sum_right {g : G} {p : Wˣ} (hp : P.allows g p)
    (s : List P.Center) (hs : (s.map (fun e => e.val.val)).sum = 1) :
    (s.map (fun e => (P.send e g).val.val)).sum = 1 := by
  have slide_sum (t : List P.Center) :
      p.val * (t.map (fun e => (P.send e g).val.val)).sum =
        (t.map (fun e => e.val.val)).sum * p.val := by
    induction t with
    | nil => simp
    | cons e t ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, add_mul, ih, P.slide hp e]
  apply p.mul_right_inj.mp
  rw [slide_sum s, hs, one_mul, mul_one]

omit [Finite W] [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff] in
private theorem list_sum_val {A : Subalgebra F W} (s : List (GI.FiniteAlgebra.Label A))
    (hs : (s.map Subtype.val).sum = 1) : (s.map (fun e => e.val.val)).sum = 1 := by
  have h := congrArg A.val hs
  simpa only [map_list_sum, List.map_map, map_one, Function.comp_def, Subalgebra.coe_val] using h

omit [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff] in
theorem cut_eq_pass {g : G} {p r : Wˣ} (hp : P.allows g p) (hr : R.allows g r)
    (h : ∀ z : Address P R,
      cut P R z x * p.val = r.val * cut P R ((motion P R).act z g) y) :
    Pass P R x y g p r := by
  obtain ⟨ls, hls⟩ := GI.FiniteAlgebra.label_sum (1 : R.coeff) IsIdempotentElem.one
    (fun z => by rw [one_mul, mul_one])
  obtain ⟨rs, hrs⟩ := GI.FiniteAlgebra.label_sum (1 : P.coeff) IsIdempotentElem.one
    (fun z => by rw [one_mul, mul_one])
  have hls' := list_sum_val ls hls
  have hrs' := list_sum_val rs hrs
  have hlsg := list_sum_right hr ls hls'
  have hrsg := list_sum_right hp rs hrs'
  have row (f : R.Center) :
      f.val.val * x * p.val = r.val * ((R.send f g).val.val * y) := by
    have step (t : List P.Center) :
        f.val.val * x * (t.map (fun e => e.val.val)).sum * p.val =
          r.val * ((R.send f g).val.val * y * (t.map (fun e => (P.send e g).val.val)).sum) := by
      induction t with
      | nil => simp
      | cons e t ih =>
        have he : f.val.val * x * e.val.val * p.val =
            r.val * ((R.send f g).val.val * y * (P.send e g).val.val) := h (f, e)
        simp only [List.map_cons, List.sum_cons, mul_add, add_mul, he, ih]
    simpa only [hrs', hrsg, mul_one] using step rs
  have full_eq (t : List R.Center) :
      (t.map (fun f => f.val.val)).sum * x * p.val =
        r.val * ((t.map (fun f => (R.send f g).val.val)).sum * y) := by
    induction t with
    | nil => simp
    | cons f t ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, mul_add, row f, ih]
  refine ⟨hp, hr, ?_⟩
  simpa only [hls', hlsg, one_mul] using full_eq ls

theorem pass_iff (t : Bool) (g : G) {p r : Wˣ} (hp : P.allows g p) (hr : R.allows g r) :
    Pass P R x (dest x y t) g p r ↔
      (network full w).Satisfies t g (corrections hp hr) := by
  constructor
  · intro h i j e
    rcases i with ⟨_ | _, f⟩ <;> rcases j with ⟨_ | _, c⟩
    · exact False.elim e
    · have m := (bridge_iff full e w t g hp hr).mp (cut_pass h (c, f))
      change (bridge full e w).symm.out t g (P.correction f hp) = R.correction c hr
      rw [← m, Arc.symm_out]
    · exact (bridge_iff full e w t g hp hr).mp (cut_pass h (f, c))
    · exact False.elim e
  · intro hs
    apply cut_eq_pass hp hr
    intro z
    by_cases nz : cut P R z x = 0
    · have hz : cut P R ((motion P R).act z g) (dest x y t) = 0 :=
        (witnesses_pass w z t g).zero_iff.mp nz
      rw [nz, hz, zero_mul, mul_zero]
    · have m : (bridge full nz w).out t g (R.correction z.1 hr) = P.correction z.2 hp :=
        hs (i := ⟨.left, z.1⟩) (j := ⟨.right, z.2⟩) nz
      exact ((bridge_iff full nz w t g hp hr).mpr m).eq

theorem solutions_eq (t : Bool) :
    (network full w).solutions t = Components.solutions P R x (dest x y t) := by
  ext g
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨p, hp, ep⟩ := P.corrections_surjective g (fun e => a ⟨.right, e⟩)
    obtain ⟨r, hr, er⟩ := R.corrections_surjective g (fun f => a ⟨.left, f⟩)
    have eq : corrections hp hr = a := by
      funext ⟨d, c⟩
      cases d
      · exact ep c
      · exact er c
    exact ⟨p, r, (pass_iff full w t g hp hr).mpr (eq.symm ▸ ha)⟩
  · rintro ⟨p, r, h⟩
    exact ⟨corrections h.right h.left, (pass_iff full w t g h.right h.left).mp h⟩

theorem solutions_target :
    (network full w).solutions true = Components.solutions P R x y :=
  solutions_eq full w true

theorem solutions_source :
    (network full w).solutions false = Components.solutions P R x x :=
  solutions_eq full w false

end Network

end GI.Auxiliary.SingleExponential.Operators.Paths
