module

public import Isomorphism.First.Quartic.Projection.Build
public import Isomorphism.First.Quartic.Projection.Program
public import Isomorphism.First.Quartic.Projection.Ordinary

@[expose] public section

/-!
# Running the ordinary projection on a plain packet

After the cyclic generators have been removed, both elementary tests
and the two bounded searches are repeated. If all tests defer, the
ordinary residual procedure is run on the same capped input.
-/

noncomputable section

namespace GI.RAM.QuarticProjection

open GI.Faithful First ShortRead.Second

variable {k i : ℕ} {A : ∀ d, 5 ≤ d → OrdinaryProjection d i}

def plainNext {d N : ℕ} (t : TopQuestion d) (he : t.J.cyclicLifts = [])
    (a : OrdinaryProjection d i) (h : BeyondLayers i N t) : t.Reply × ℕ :=
  a.run N t ⟨h,by rw [t.J.empty_index he]; exact h.2.1⟩ he

theorem plain_run (L : Listing) (e : ℕ) (P : OrdinaryResidual k A)
    (d : ℕ) (hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : NeedsLayers i N t)
    (he : t.J.cyclicLifts = []) (s : State) (hp : s.reg 26 = Codec.nat.put d)
    (hs : Clean k s) :
    let z := (A d hd).compare e N t h he
    RunsTo (layerCode k L P.code) (s.set 0 (project N t)) (s.set 0 (answer t z.1))
      (layerCost k L P.C * (N+2+d+z.2)^(layerPower k L P.b)) :=
  layer_run k L e h (plainNext t he (A d hd)) s hp hs P.code P.C P.b
    (fun v => P.run d hd N t ⟨v,by rw [t.J.empty_index he]; exact v.2.1⟩ he s hp hs)

theorem plain_after (L : Listing) (e : ℕ) (P : OrdinaryResidual k A)
    (d : ℕ) (hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : SmallIndex i N t)
    (he : t.J.cyclicLifts = []) (s : State) (hp : s.reg 26 = Codec.nat.put d)
    (hs : Clean k s) :
    let z := (A d hd).solve e N t h he
    RunsTo (dispatch (exhaustiveCode k) (layerCode k L P.code))
      (s.set 0 (choose N t)) (s.set 0 (answer t z.1))
      (6 + (coefficient + layerCost k L P.C) *
        (N+2+d+z.2)^(max (8*commonPower) (layerPower k L P.b))) := by
  dsimp only [OrdinaryProjection.solve]
  split
  · rename_i r hq
    simp only [choose,hq]
    exact (ready _ _ _ _).mono (by omega)
  · rename_i hq
    simp only [choose,hq]
    split
    · rename_i ha
      simp only [ha, decide_true]
      apply defer
      rw [Nat.add_mul]
      exact (exhaustive_run k d N t s h.1 hs).mono ((Cap.scale
        (Nat.add_le_add_left (Nat.le_add_left _ _) _) (by omega) (le_max_left _ _)).trans
          (Nat.le_add_right _ _))
    · rename_i ha
      simp only [ha, decide_false]
      apply defer
      rw [Nat.add_mul]
      exact (plain_run L e P d hd N t ⟨h,hq,ha⟩ he s hp hs).mono ((Cap.scale
        (Nat.add_le_add_left (Nat.le_add_left _ _) _) (by omega) (le_max_right _ _)).trans
          (Nat.le_add_left _ _))

theorem ordinary_code (L : Listing) (e : ℕ) (P : OrdinaryResidual k A) :
    ∃ M : OrdinaryProgram k e A, M.code = program k (layerCode k L P.code) := by
  obtain ⟨C,b,pre⟩ := Classical.choose_spec (prepare k)
  let R := coefficient + layerCost k L P.C
  let u := max (8*commonPower) (layerPower k L P.b)
  refine ⟨⟨program k (layerCode k L P.code), 7+C+R, max b u, ?_⟩, rfl⟩
  intro d hd N t h he s hp hs
  have a := pre d N t s h.1 hp (fun j hj => hs j (.inr hj))
  have z := plain_after L e P d hd N t h he s hp hs
  let v := N+2+d+((A d hd).solve e N t h he).2
  have hv : 0 < v := by unfold v; omega
  refine (a.seq z).mono ?_
  change 1+C*(N+2+d)^b+(6+R*v^u) ≤ (7+C+R)*v^(max b u)
  rw [Nat.add_mul (7+C) R, Nat.add_mul 7 C]
  have hn := Nat.one_le_pow (max b u) v hv
  have hl := Cap.scale (A := C) (show N+2+d ≤ v by unfold v; omega) hv (le_max_left b u)
  have hr := Cap.scale (A := R) (le_refl v) hv (le_max_right b u)
  omega

def ordinary (L : Listing) (e : ℕ) (P : OrdinaryResidual k A) : OrdinaryProgram k e A :=
  Classical.choose (ordinary_code L e P)

theorem ordinary_program (L : Listing) (e : ℕ) (P : OrdinaryResidual k A) :
    (ordinary L e P).code = program k (layerCode k L P.code) :=
  Classical.choose_spec (ordinary_code L e P)

end GI.RAM.QuarticProjection
