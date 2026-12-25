module

public import Isomorphism.First.Caller.Dispatch.Scan
public import Isomorphism.First.Caller.Dispatch.Test
public import Isomorphism.First.Caller.Dispatch.Overflow

@[expose] public section

/-!
# The long branch, including all image-search outcomes

The recovered list is used in full when it fits. Only overflow enters
the primitive service. Both alternatives execute on exactly the
ordered log prescribed by the layer dialogue.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Long

open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Cap GI.Tables

variable {deg k a d n m : ℕ} {r : Rates} {M : Orbits.Services r a}
    (S : First.Scan.Routine) (L : ListedBlock deg k r) (B : ResidualBlock deg k M)

def decideCode (deg : ℕ) (listed service : Block) :=
  select listed (ResidualBlock.codeAfter deg service)

def program (S : First.Scan.Routine) (a deg : ℕ) (listed service : Block) :=
  Block.seq (.basic (Host.route S a deg)) (decideCode deg listed service)

def branchExp := max L.b B.exponent

def branchFactor := 3 + L.A + B.factor

def exponent := max (Host.powerBound S a deg) (branchExp L B)

def factor := 1 + Host.ratio S a deg + branchFactor L B

variable (hd : 5 ≤ d) (hm : (M d hd).Correct)
    (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (f : w.FirstReplies h hf r) (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))
    {ρ : RightAction w.baseGroup (Fin n)} {σ : RightAction w.baseGroup (Fin m)}
    (p : Layer ρ σ) (i : Fin m) (c : Cells w.baseGroup n) (u : w.baseGroup)
    (hn : n ≤ (w.firstTable h hf).rows) (hp : (p.children i).action.Primitive)
    (hl : ¬ (p.children i).points.length ≤ d)
    (hc : Compatible ρ (entries c)) (hs : SmallCells w.p c)

include hm hv hc hs in
theorem branch_run (s : State) (hr : ready deg w h hf s) :
    let R := w.firstBase h hf
    let D := p.dispatch R i c u (w.firstTable h hf) ((by decide : 1 ≤ 5).trans hd)
      hn hp hl (M d hd)
    let N := longCost a w h hf f D (alignedRaw R p i c u)
    LocalRun (Resolve.rawPort k w h hf f) (decideCode deg L.code B.code)
      (s.set 0 (scanned w h hf p i c u a)) (s.set 0 (Orbits.wire w h hf (D.run f)))
      (D.requests f) (branchFactor L B * N^branchExp L B) := by
  dsimp only
  let R := w.firstBase h hf
  let t := w.firstTable h hf
  let raw := alignedRaw R p i c u
  unfold Layer.dispatch
  split
  · rename_i l he
    simp only [scanned,he]
    let D := p.listed R i c u r t ((by decide : 1 ≤ 5).trans hd) l
    let N := longCost a w h hf f D raw
    have hN : 0 < N := by unfold N longCost Orbits.cost; omega
    have hx := (Image.covers (p.children i).action _ (Layer.stabilizerList_exact R i) (cap := limit R t a) he).1
    have ht : Orbits.cost w h hf f D + l.length + raw.length ≤ N := by
      change l.length ≤ limit R t a at hx
      unfold N longCost
      unfold R t at hx
      omega
    have hr' := hr.set (listedInput R p i c u l)
    have hb : LocalRun (Resolve.rawPort k w h hf f) L.code
        (s.set 0 (listedInput R p i c u l))
        (s.set 0 (Orbits.wire w h hf (D.run f))) (D.requests f)
        (L.A * (Orbits.cost w h hf f D + l.length + raw.length)^L.b) := by
      have e := L.run d hd w h hf f hv p i c u l hn hs _ hr'.1 hr'.2 (State.set_here ..)
      rw [State.set_set] at e
      exact e
    have hq := hb.mono (Orbits.scale ht hN (show L.b ≤ branchExp L B from le_max_left _ _))
    refine (select_yes _ hq).mono ?_
    have hz : 0 < N^branchExp L B := Nat.pow_pos hN
    change 3+L.A*N^branchExp L B ≤ branchFactor L B * N^branchExp L B
    simp only [branchFactor,Nat.add_mul]
    omega
  · rename_i he
    simp only [scanned,he]
    let x := p.residual R i c u t hn hp hl he
    let D := ((M d hd).expand R t x).bind fun z => .done (shrink R z)
    let N := longCost a w h hf f D raw
    have hN : 0 < N := by unfold N longCost Orbits.cost; omega
    have hb := B.after_run hd hm w h hf f hv x ⟨hc,hs⟩ _ (hr.set raw) (State.set_here ..)
    dsimp only at hb
    rw [State.set_set] at hb
    have hq := hb.mono (Orbits.scale (le_refl N) hN
      (show B.exponent ≤ branchExp L B from le_max_right _ _))
    refine (select_no _ hq).mono ?_
    have hz : 0 < N^branchExp L B := Nat.pow_pos hN
    change 3+B.factor*N^branchExp L B ≤ branchFactor L B * N^branchExp L B
    simp only [branchFactor,Nat.add_mul]
    omega

end GI.Graph.FirstPlans.Frame.Layers.Long
