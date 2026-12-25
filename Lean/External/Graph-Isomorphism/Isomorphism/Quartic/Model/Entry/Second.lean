module

public import Isomorphism.Quartic.Model.Entry.Source
public import Isomorphism.First.Quartic.Large.Second.Compile

@[expose] public section

/-!
# Entry on the whole-cover frame

The second copy uses the one-coordinate constructor and preserves the
suspended parent word. Each short question is replaced by its full
projection and diagonal calculation with the original request trace.
-/

noncomputable section

namespace GI.Quartic.Large.Entry.Source

open GI.RAM
open GI.Faithful.Ordinary (Rules whole_exact)
open GI.Graph.FirstPlans.Alternative.Promoted (held witness)

variable {k : ℕ} {c : Rules} {A : Solvers c} (C : Entry.Source k A)
    (e : ℕ) (layers : Bound.Monomial) {P : Projections c} (hp : ∀ d hd, (P d hd).Correct)
    (B : TopProgram k P)

def second : SecondBlock k (secondPlan A e layers P) :=
  let h := Whole.resolve_run B e layers hp
  let a := h.choose
  let b := h.choose_spec.choose
  let r := C.b+max 1 C.b*b
  { code := C.code.substitute (Whole.localCode k B.code)
    A := C.A*(a*(3+C.A)^b+1)*Whole.volume_bound.choose^r
    b := Whole.volume_bound.choose_spec.choose*r
    run := by
      intro d hd x i hc g hg w
      dsimp only
      rw [Whole.normal]
      let t := (A d hd).expand i.val (Faithful.Ordinary.whole i.val) (whole_exact i.val)
      let sub := Whole.request hd x e layers P i
      let q := t.substitute sub
      let f := Query.induced sub g
      let N := x.degree+2+d+(i.val.degree+2)+q.localCost g+w.length
      have hN : 0 < N := by unfold N; omega
      have hcq : q.localCost g ≤ N := by unfold N; omega
      have hdeg : i.val.degree+2 ≤ N := by unfold N; omega
      obtain ⟨hj,hw⟩ := Whole.compact i.val hc hdeg
      have hfees : t.localCost f+(t.requests f).length ≤ q.localCost g :=
        Whole.covered hd x e layers P i g t
      obtain ⟨n,run,hn⟩ := C.run d hd x.degree i.val (Faithful.Ordinary.whole i.val) (whole_exact i.val) (.whole i.val) hc
        f (Whole.wires N) (Whole.answers hd x e layers P i g (hp d hd) hg)
        (Whole.packet hd x e layers P i g t hcq (hp d hd) hg) w
      have hroom : x.degree+2+d+(shortWord (Faithful.Ordinary.whole i.val)).length+t.localCost f+
          (t.requests f).length+Whole.wires N+w.length ≤ Whole.volume N := by
        unfold Whole.volume
        unfold N at *
        omega
      have hi : n ≤ C.A*(Whole.volume N)^C.b :=
        hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hroom _))
      let log := fun z => (sub z).requests g
      obtain ⟨m,hr,hm⟩ := run.substitute (D := channel k x g) (sub := Whole.localCode k B.code)
        (B := a*(3*Whole.volume N+n)^b) rfl (witness k d) log (by
          intro z hz u hu
          change ((held _ _ w (witness k d)).reg (29+k)).length + n ≥ u.length at hu
          rw [Whole.held_saved] at hu
          have hcost : (sub z).localCost g ≤ q.localCost g := substitution_fee t sub g z hz
          obtain ⟨l,he,hl⟩ := h.choose_spec.choose_spec hd x i
            (Exact.asSecond hd e layers i.val z) g hg u
          have hfit : i.val.measure+2+d+(sub z).localCost g+u.length+1 ≤ 3*Whole.volume N+n := by
            unfold Whole.volume
            unfold N at *
            omega
          exact ⟨l,he,hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfit _))⟩)
      rw [Query.run_substitute,Query.requests_substitute]
      exact ⟨m,hr,Whole.price hN hi hm⟩ }

theorem second_code :
    (C.second e layers hp B).code = C.code.substitute (Whole.localCode k B.code) := rfl

end GI.Quartic.Large.Entry.Source
