import Curvature.Initial.ForcedStrip.FirstTheta

/-!
# The two parabolic estimates and the ordinary traces

Theorem 49.24 (`st:initial-angular:first-theorem`). Use the incoming
values on the closed initial leaf in (P1). The ordinary traces of v
and r are retained in addition to the essential suprema occurring in
the first lapse size. The graph trace for v supplies the missing
pointwise supremum in the closed strip.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.First
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Norms (timeSup leafH mixedH stripSup)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

section
variable (F : Phase) (g : Field) (w : Sphere) (d : Direction w)
local notation "v" => F.v w g d
local notation "r" => F.r w g d

def total := F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d

def ordinary := timeSup (fun s => leafH F w s 1 v) +
  timeSup (fun s => leafH F w s (-1/2) r)

def source := mixedH F w 2 0 (F.L g w v) + mixedH F w 2 (-3/2) (F.L g w r)

def parabolic :=
  (mixedH F w 2 2 v + timeSup (fun s => leafH F w s 1 v)) +
  (mixedH F w 2 (1/2) r + timeSup (fun s => leafH F w s (-1/2) r) +
    mixedH F w 2 (-3/2) (F.nScalar g w r))

end

def embedding := (Sobolev.embeddingConstant 2 (5/4)).toReal
def lapseCost (CL C : ℝ) := 1 + (2 + embedding * (1 + CL)) * CL * C

theorem embedding_nonneg : 0 ≤ embedding := ENNReal.toReal_nonneg

theorem lapseCost_one {CL C : ℝ} (hc : 1 ≤ CL) (hC : 0 ≤ C) : 1 ≤ lapseCost CL C := by
  have hp := zero_lt_one.trans_le hc
  have he := embedding_nonneg
  exact le_add_of_nonneg_right (by positivity)

variable {τ : Types} {CL ε C : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w)

local notation "v" => F.v w g d
local notation "r" => F.r w g d
local notation "P" => parabolic F g w d
local notation "B" => total F g w d
local notation "L" => ENNReal.ofReal CL
local notation "δ" => ENNReal.ofReal ε

include H

theorem total_finite : B < ⊤ := by
  obtain ⟨ha,ht,hm,_⟩ := H.closure_finite d
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hm,ha⟩,ht⟩

theorem parabolic_bound (hf : source F g w d < ⊤) : P ≤ L * source F g w d := by
  obtain ⟨hv,hr⟩ := ENNReal.add_lt_top.mp hf
  have h₁ := H.calculus.angular.first w d (fun _ hx => (H.incoming_zero d hx).1) hv
  have h₂ := H.calculus.angular.normal w d (fun _ hx => (H.incoming_zero d hx).2.2.1) hr
  rw [Phase.parabolicSize,zero_add,zero_add] at h₁
  rw [Phase.parabolicSize,show (-3:ℝ)/2 + 2 = 1/2 by norm_num,
    show (-3:ℝ)/2 + 1 = -1/2 by norm_num] at h₂
  rw [source,mul_add]
  exact add_le_add (le_self_add.trans h₁) h₂

omit H in
theorem parabolic_inputs :
    mixedH F w 2 (1/2) r + mixedH F w 2 2 v + ordinary F g w d ≤ P := by
  unfold ordinary parabolic
  exact le_trans (le_of_eq (by ring)) (add_le_add_right le_self_add
    (mixedH F w 2 2 v + timeSup (fun s => leafH F w s 1 v)))

theorem graph_bound (hf : P < ⊤) :
    timeSup (fun s => leafH F w s (5/4) v) ≤ (1 + L) * P := by
  have hv := H.inverse.regular_v H.ambient d
  have h₀ := VectorTrace.scalar_trace hv (H.finite.time w d) (fun _ hx => (H.collar_lapse d hx).1)
  have he : mixedH F w 2 (1/2) r + mixedH F w 2 2 v ≤ P :=
    le_self_add.trans (parabolic_inputs d)
  have h₁ : mixedH F w 2 (1/2) r ≤ P := le_self_add.trans he
  have h₂ : mixedH F w 2 2 v ≤ P := le_add_self.trans he
  have ht := H.calculus.chart.estimate w v hv (h₁.trans_lt hf) (h₂.trans_lt hf)
  have hε := ENNReal.ofReal_le_one.mpr H.ambient.unit
  have hl : δ * mixedH F w 2 2 v ≤ mixedH F w 2 2 v := mul_le_of_le_one_left zero_le hε
  rw [add_mul,one_mul]
  exact h₀.2.2.1.trans (add_le_add h₂ (ht.trans
    (mul_le_mul_right ((add_le_add_right hl _).trans he) L)))

theorem lapse_sup (hf : P < ⊤) :
    stripSup F w v ≤ ENNReal.ofReal embedding * ((1+L) * P) := by
  have hv := H.inverse.regular_v H.ambient d
  have hg := graph_bound H d hf
  refine iSup₂_le ?_
  rintro _ ⟨⟨s,y⟩,hs,rfl⟩
  have hh : leafH F w s (5/4) v ≤ (1+L)*P :=
    (le_iSup₂_of_le s hs.1 le_rfl).trans hg
  exact (VectorTrace.pointwise hv hs.1 (hh.trans_lt (by finiteness)) y).trans
    (mul_le_mul_right hh _)

theorem lapse_trace (hf : P < ⊤) :
    F.A₁ w g d + ordinary F g w d ≤ (2 + ENNReal.ofReal embedding * (1 + L)) * P := by
  have hv := Norms.mixedH_top_le (H.inverse.regular_v H.ambient d) 1
  have hr := Norms.mixedH_top_le (H.inverse.regular_r H.ambient d) (-1/2)
  have he : F.A₁ w g d ≤ P + stripSup F w v := by
    refine le_trans (add_le_add_left (add_le_add
      (add_le_add_left (add_le_add_left (add_le_add_left hv _) _) _) hr) _) ?_
    unfold parabolic
    exact le_of_eq (by ring)
  have ht : ordinary F g w d ≤ P := le_add_self.trans (parabolic_inputs d)
  exact (add_le_add (he.trans (add_le_add_right (lapse_sup H d hf) _)) ht).trans_eq (by ring)

theorem lapse_bound
    (hsource : source F g w d ≤ ENNReal.ofReal C * δ * B) :
    F.A₁ w g d + ordinary F g w d ≤ ENNReal.ofReal (lapseCost CL C) * δ * B := by
  have hc := zero_lt_one.trans_le H.ambient.constant
  have he := embedding_nonneg
  have hb := total_finite H d
  have hp := (parabolic_bound H d (hsource.trans_lt (by finiteness))).trans
    (mul_le_mul_right hsource _)
  refine (lapse_trace H d (hp.trans_lt (by finiteness))).trans ?_
  refine (mul_le_mul_right hp _).trans (le_trans ?_
    (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_left zero_le_one : (2 + embedding * (1 + CL)) * CL * C ≤ lapseCost CL C))
      δ) B))
  simp (disch := positivity) only [ENNReal.ofReal_mul,ENNReal.ofReal_add,ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat]
  exact le_of_eq (by ring)

end Curvature.Initial.ForcedStrip.First
