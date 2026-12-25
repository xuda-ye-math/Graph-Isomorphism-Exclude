module

public import GIReduce.Bound.Ordinary.TopPrincipal.Enumeration.Mixed.Evaluation
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.WideModel
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Local

@[expose] public section

/-!
# A mixed test on every coset of the row subgroup

The input and replies stay on the original permutation cover. Only
the outer action needs a composition bound. The mixed test and scalar
recovery issue no requests to a recursive string solver. Their full
internal prices are retained in the two dispatch results. A call to
this installed procedure counts once at the enclosing chart interface.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.WideLabel

open GI.Faithful.Ordinary.Elementary.Completion.Ticket GI.FiniteAlgebra
open GI.FiniteAlgebra.Transport GI.Position.Batches GI.Primitive Module

variable {p d b k n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V] {A : C.Action i F V}
    (D : WideLabel A b)

def inBasis (e : Basis (Fin n) F V) : WideLabel A b :=
  { D with formal := { D.formal with n := n, basis := e } }

def Respects : Prop :=
  ∀ u : D.K, u.val.val ∈ N.action.left.ker → D.layout.outer D.formal.map u = 1

omit [DecidableEq P] in
theorem relativeBound (h : D.Respects) :
    GammaHat d (D.layout.outer D.formal.map.range.subtype).range := by
  let q := N.action.left.rangeRestrict.comp
    ((C.labels.stabilizer i).subtype.comp D.K.subtype)
  let f := (D.layout.outer D.formal.map.range.subtype).rangeRestrict.comp D.formal.φ
  have hf : Function.Surjective f :=
    (D.layout.outer D.formal.map.range.subtype).rangeRestrict_surjective.comp D.formal.onto
  have hk : q.ker ≤ f.ker := by
    intro u hu
    exact Subtype.ext (h u (congrArg Subtype.val (MonoidHom.mem_ker.mp hu)))
  obtain ⟨z,hz,_⟩ := Simple.descend_range q f hf hk
  exact GammaHat.of_surjective z hz (N.bounded.subgroup q.range)

omit [DecidableEq P] in
theorem positions : 2 ^ Fintype.card D.X ≤ N.dimension ^ (128 + 2) := by
  have hs := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Fintype.card_le_of_injective D.charge.assign.slot D.charge.assign.slot.injective)).trans
      D.charge.count
  have hc : Fintype.card D.layout.LetterRow + Fintype.card D.layout.LocalRow = Fintype.card D.X := by
    have h : Fintype.card D.layout.LocalRow = Fintype.card D.X - Fintype.card D.layout.LetterRow :=
      Fintype.card_subtype_compl (fun x => D.layout.letter (D.layout.color x) = true)
    rw [h,Nat.add_sub_of_le (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)]
  rw [← hc,pow_add,pow_add]
  exact Nat.mul_le_mul D.letters hs

omit [DecidableEq P] in
theorem degree (hd : 5 ≤ d) : Fintype.card D.X ≤ (adaptive d N.dimension).d^10 := by
  let s := adaptive d N.dimension
  have h : 128 + 2 ≤ s.d ^ 8 :=
    (by decide : 128 + 2 ≤ 5^8).trans (Nat.pow_le_pow_left (hd.trans (adaptive_ge d _)) _)
  have h₁ := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N.dimension).le
  have hu := D.positions.trans (Nat.pow_le_pow_left h₁ _)
  rw [← pow_mul] at hu
  exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hu).trans
    ((Nat.mul_le_mul (adaptive_log d _) h).trans_eq (pow_add s.d 2 8).symm)

variable [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F)
    (hd : 5 ≤ d) (h : D.Respects) (v w : V)

def branch (g : C.labels.stabilizer i) :
    Dispatch.Result (A.test v w D.K g) 0 (D.layout.enumerationPrice (adaptive d N.dimension)) := by
  let R := D.formal.enumerationTest e (adaptive d N.dimension)
    ((vectorLimit_pos d).trans_le (adaptive_limit _ _)) (hd.trans (adaptive_ge d _))
    (D.degree hd) le_rfl (adaptive_gamma (D.relativeBound h).gamma) v (A.ρ.act g⁻¹ w)
  refine R.replace ?_
  ext u
  simp only [Chart.Action.test,Set.mem_ofPred_eq,inv_one,A.ρ.act_one]

variable (s : List (C.labels.stabilizer i)) (hs : listGroup s = ⊤)

abbrev branches := tails D.K D.formal.member D.formal.member_iff s (N.dimension^838)

def enumerationLines : Dispatch.Result (A.lines v w) 0
    (N.dimension^838 * D.layout.enumerationPrice (adaptive d N.dimension)) := by
  have hw := tails_spec D.K D.formal.member D.formal.member_iff s (N.dimension^838) hs D.index
  exact (Dispatch.Result.gather D.K
    (fun g => (D.branch e hd h v w g).replace (A.test_eq v w D.K g))
    (D.branches s) hw.2 (A.closed v w)).relax (Nat.mul_le_mul_right _ hw.1)

variable [DecidableEq F] [Finite F] (x : N.VectorPair)

def enumerationResult :=
  A.recover D.formal.basis e x (D.enumerationLines e hd h (A.π x.source) (A.π x.target) s hs)

def installed {cost : ℕ} (hc : 1 ≤ cost) : C.Local x i cost :=
  let z := C.relativeDispatch x i (D.enumerationResult e hd h s hs x)
  ⟨z.reply,z.exact,z.short,1,hc⟩

end GI.Vector.Affine.Frame.Coordinate.WideLabel

end
