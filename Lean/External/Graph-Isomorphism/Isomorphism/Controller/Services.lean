module

public import Isomorphism.Controller.TraceBound
public import Isomorphism.GraphReduction

@[expose] public section

/-!
# Linking the greedy controller to a string implementation

The assembled controller already handles order zero. The bound uses
the actual cross-graph call count, so only three times the padded
service coefficient enters the final polynomial.
-/

namespace GI.Graph.Controller

open GraphCost

variable {ctx : Interface} {body : RAM.Block} {A k : ℕ}

def localCoefficient (A C b : ℕ) := (4865+A) + 3*C*409602^b

def publicCoefficient (A C a b : ℕ) :=
  localCoefficient A C b * 2^(a * 5 * loglogUp 5)

def publicExponent (k b : ℕ) := max (max 8 (k+2)) (2+12*b)

theorem publicCoefficient_pos (A C a b : ℕ) : 0 < publicCoefficient A C a b :=
  Nat.mul_pos (by unfold localCoefficient; omega) (Nat.pow_pos (by decide))

private theorem total {n d : ℕ} (qs : List (Request d)) (A k C a b work : ℕ)
    (hl : work ≤ (4865+A)*(n+2)^max 8 (k+2)) (hn : qs.length ≤ 3*n^2)
    (hw : ∀ q ∈ qs, q.payload.encode.length ≤ 409600*(n+2)^12) :
    work + (qs.map fun q => Budget C a b q.payload.encode.length d).sum ≤
      Budget (localCoefficient A C b) a (publicExponent k b) n d := by
  let B := C * 2^(a*d*loglogUp d) * (409602*(n+2)^12)^b
  have cost : (qs.map fun q => Budget C a b q.payload.encode.length d).sum ≤
      Budget (3*C*409602^b) a (2+12*b) n d := by
    calc
      _ ≤ qs.length * B := Query.map_sum_le _ _ _ fun q hq =>
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (request_padding (hw q hq)) b)
      _ ≤ (3*(n+2)^2)*B :=
        Nat.mul_le_mul_right _ (hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))
      _ = _ := by
        unfold B Budget
        rw [Nat.mul_pow,← Nat.pow_mul,Nat.pow_add]
        ring
  have pos : 0 < n+2 := by omega
  have factor : 1 ≤ 2^(a*d*loglogUp d) := Nat.one_le_pow _ _ (by decide)
  unfold Budget at cost ⊢
  rw [localCoefficient,publicExponent,add_mul,add_mul]
  exact Nat.add_le_add
    (hl.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ factor)
      (Nat.pow_le_pow_right pos (le_max_left _ _))))
    (cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_right _ _))))

theorem ofRooted_link (hd : 31 ≤ ctx.degree) (solver : Rooted.Solves ctx body A k)
    (kernel : StringImplementation ctx) {n d : ℕ} {G H : SimpleGraph (Fin n)} {input : Bits}
    (hG : DegreeBound G d) (hH : DegreeBound H d) (word : GraphEncoding G H input) :
    Answers (graphProgram (ofRooted hd solver) kernel) G H input
      (Budget (publicCoefficient A kernel.C kernel.a kernel.b) kernel.a
        (publicExponent k kernel.b) n d) := by
  obtain ⟨r,t,hr,ht,rfl⟩ := word
  have five : 5 ≤ internalDegree r t := le_max_left _ _
  have deg := (actualDegree_le_iff hr ht d).mpr ⟨hG,hH⟩
  obtain ⟨s,w,qs,answer,e,ok,out,count,width,price⟩ :=
    ofRooted_trace hd solver hr ht (kernel.short _ five)
  refine answers_iff.mpr ⟨answer,ok,e.runsIn out (kernel.execute _ five) ?_⟩
  rw [← out]
  exact (total qs _ _ _ _ _ _ price count (fun q hq => (width q hq).1)).trans
    (budget_internal deg)

theorem uniform_of_rooted (hd : 31 ≤ ctx.degree) (solver : Rooted.Solves ctx body A k)
    (kernel : StringImplementation ctx) : UniformGI :=
  ⟨graphProgram (ofRooted hd solver) kernel,publicCoefficient A kernel.C kernel.a kernel.b,
    kernel.a,publicExponent k kernel.b,publicCoefficient_pos ..,
    fun _ _ _ _ _ => ofRooted_link hd solver kernel⟩

end GI.Graph.Controller
