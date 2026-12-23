import Curvature.ProductSlab.WaveTransfer.Residual
import Curvature.ProductSlab.Impulse.Operators

/-!
# Graph waves in the cap norms of a common chart

For Proposition `st:homrestart:wave-transfer:maps`. On a common chart with positive weight the graph
waves satisfy `‖y(t)‖_{*,t} ≤ C_U(‖y(s)‖_{*,s} + ‖F‖)` with `C_U = 3C_f`, and their difference from
the homogeneous evolution of `y(s)` is bounded by the source alone. A graph wave with a classical
source which is the pair of a smooth function at one time is its classical pair at every time.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Impulse (CapNorm)
open Restart.Completed (Graph HomOne graphConstant metricSlope sizeTwo sizeZ)
open Wave.Normal

section Norms

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup X]
  [NormedSpace ℂ X]

/-- The operator norm `‖T‖_{X→p}` of a map into the space with the seminorm p. -/
def intoCapNorm (p : Seminorm ℂ E) (T : X →L[ℂ] E) : ℝ := sInf {c | 0 ≤ c ∧ ∀ k, p (T k) ≤ c * ‖k‖}

theorem intoCapNorm_nonneg (p : Seminorm ℂ E) (T : X →L[ℂ] E) : 0 ≤ intoCapNorm p T :=
  Real.sInf_nonneg fun _ h => h.1

theorem intoCapNorm_least {p : Seminorm ℂ E} {T : X →L[ℂ] E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k, p (T k) ≤ c * ‖k‖) : intoCapNorm p T ≤ c := csInf_le ⟨0,fun _ h => h.1⟩ ⟨hc,h⟩

/-- The operator norm into an equivalent norm is attained as a bound. -/
theorem intoCapNorm_le {p : Seminorm ℂ E} {M : ℝ} (hM : 1 ≤ M) (hp : CapNorm p M) (T : X →L[ℂ] E)
    (k : X) : p (T k) ≤ intoCapNorm p T * ‖k‖ := by
  have hne : {c : ℝ | 0 ≤ c ∧ ∀ k, p (T k) ≤ c * ‖k‖}.Nonempty := by
    refine ⟨M * ‖T‖,by positivity,fun k => (hp _).2.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (T.le_opNorm k) (zero_le_one.trans hM)
  rcases (norm_nonneg k).eq_or_lt with h0 | h0
  · obtain ⟨c,-,hc⟩ := hne
    have h := hc k
    rw [← h0,mul_zero] at h ⊢
    exact h
  · rw [← div_le_iff₀ h0]
    exact le_csInf hne fun c hc => (div_le_iff₀ h0).mpr (hc.2 k)

theorem path_difference {J : Type*} [TopologicalSpace J] (y z : C(J, E)) (r : J) :
    (y + (-1:ℂ) • z) r = y r - z r := by
  rw [ContinuousMap.add_apply,ContinuousMap.smul_apply,neg_one_smul,sub_eq_add_neg]

end Norms

/-- The difference of a wave and a homogeneous wave solves the equation with the same source. -/
theorem homogeneous_difference {a b Λ : ℝ} {N : NormalMetric a b Λ} {θ : Ioc (0:ℝ) 1}
    {y z : C(Icc a b, Graph θ)} {F : HomForcing a b}
    (e : WaveEquation N (graphPosition N.lt.le y) (graphVelocity N.lt.le y) fun t => (F t).value)
    (e' : WaveEquation N (graphPosition N.lt.le z) (graphVelocity N.lt.le z)
      fun t => ((0 : HomForcing a b) t).value) :
    WaveEquation N (graphPosition N.lt.le (y + (-1:ℂ) • z))
      (graphVelocity N.lt.le (y + (-1:ℂ) • z)) fun t => (F t).value := by
  have h₁ := graph_combine e e' (-1)
  have h₂ : F + (-1:ℂ) • (0 : HomForcing a b) = F := by rw [smul_zero,add_zero]
  rwa [h₂] at h₁

section Position

variable {a b : ℝ} (hab : a ≤ b) {θ : Ioc (0:ℝ) 1}

theorem position_combine (y z : C(Icc a b, Graph θ)) (c : ℂ) :
    stripDist a b (graphPosition hab (y + c • z)) =
      stripDist a b (graphPosition hab y) + c • stripDist a b (graphPosition hab z) := by
  have s₁ := Impulse.Source.smul c (graphPosition_curve hab z).source
  have s₂ := Impulse.Source.add (graphPosition_curve hab y).source s₁.1
  rw [← s₁.2,← s₂.2]
  refine (Impulse.strip_congr_source s₂.1 (.of_forall fun t => ?_)).symm
  exact ((EventuallyEq.refl _ _).add (Impulse.position_smul hab z c t)).trans
    (Impulse.position_add hab y (c • z) t)

/-- The position of a path as a distribution on the open strip, complex linear in the path. -/
def positionDist : C(Icc a b, Graph θ) →ₗ[ℂ] 𝓓'(openStrip a b, ℂ) :=
  combinationMap (fun y => stripDist a b (graphPosition hab y)) (position_combine hab)

end Position

section Chart

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ} (hc : CommonChart D W Λ K ε M η)

/-- The uniform equivalence factor `max(1,C_Λ(1+L))` of the cap norms. -/
def capEquivalence (D : Data S) (W : Window S) (Λ : ℝ) : ℝ :=
  max 1 (graphConstant Λ * (1 + (metricSlope D.leaf W.a W.b).toReal))

theorem one_le_capEquivalence (D : Data S) (W : Window S) (Λ : ℝ) : 1 ≤ capEquivalence D W Λ :=
  le_max_left _ _

namespace CommonChart

theorem cap_equiv (t : Icc W.a W.b) : CapNorm (hc.cap t) (capEquivalence D W Λ) :=
  capNorm_equiv (hc.sliceMetric t.2)

/-- The cap norm in terms of the sizes with values in `[0,∞]` and the weight `η > 0`. -/
theorem cap_eq (hη : 0 < η) (t : Icc W.a W.b) (y : Graph (chartWeight η)) :
    ENNReal.ofReal (hc.cap t y) =
      sizeTwo (D.leaf t) y + ENNReal.ofReal η * sizeZ (D.leaf t) (Graph.position y) :=
  (capNorm_eq (hc.sliceMetric t.2) y).trans (congrArg (fun r : ℝ => sizeTwo (D.leaf t) y +
    ENNReal.ofReal r * sizeZ (D.leaf t) (Graph.position y)) (hc.weight_eq.1 hη))

include hc in
theorem cauchy_nonneg : 0 ≤ cauchyConstant K := zero_le_one.trans (one_le_cauchy hc.cut.one_le)

/-- The weighted bound of the graph waves in the cap norms, with the constant `C_U = 3C_f`. -/
theorem cap_weighted (hη : 0 < η) {F : HomForcing W.a W.b}
    {y : C(Icc W.a W.b, Graph (chartWeight η))}
    (e : WaveEquation hc.cut.normal (graphPosition W.lt.le y) (graphVelocity W.lt.le y)
      fun t => (F t).value) (s t : Icc W.a W.b) :
    hc.cap t (y t) ≤ cauchyConstant K * (hc.cap s (y s) + hc.srcNorm F) := by
  have h₁ := (le_iSup (fun t : W.J => sizeTwo (D.leaf t) (y t) +
    ENNReal.ofReal η * sizeZ (D.leaf t) (Graph.position (y t))) t).trans
      (hc.graph_weighted e s le_rfl hc.weight_le).1
  rw [← hc.cap_eq hη t,add_right_comm,← hc.cap_eq hη s,← hc.srcNorm_eq,
    ← ENNReal.ofReal_add (apply_nonneg _ _) (apply_nonneg _ _),← cauchyConstant,
    ← ENNReal.ofReal_mul hc.cauchy_nonneg] at h₁
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.cauchy_nonneg
    (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))).mp h₁

/-- The homogeneous evolution is bounded by `C_U` between the cap norms. -/
theorem evolution_cap (hη : 0 < η) (t s : Icc W.a W.b) (z : Graph (chartWeight η)) :
    hc.cap t (hc.graphEvolution t s z) ≤ cauchyConstant K * hc.cap s z := by
  have h₁ := hc.cap_weighted hη (hc.graph_determined.path_mem s z) s t
  rwa [hc.graph_determined.path_self,map_zero,add_zero] at h₁

/-- The difference of a graph wave from the homogeneous evolution of its value at s is bounded by
the source alone. -/
theorem cap_compare (hη : 0 < η) {F : HomForcing W.a W.b}
    {y : C(Icc W.a W.b, Graph (chartWeight η))}
    (e : WaveEquation hc.cut.normal (graphPosition W.lt.le y) (graphVelocity W.lt.le y)
      fun t => (F t).value) (s t : Icc W.a W.b) :
    hc.cap t (y t - hc.graphEvolution t s (y s)) ≤ cauchyConstant K * hc.srcNorm F := by
  let z := hc.graph_determined.path s (y s)
  have h₁ := hc.cap_weighted hη (homogeneous_difference (N := hc.cut.normal) e
    (hc.graph_determined.path_mem s (y s))) s t
  have h₂ : (y + (-1:ℂ) • z) s = 0 :=
    (path_difference y z s).trans (sub_eq_zero.mpr (hc.graph_determined.path_self s (y s)).symm)
  have h₃ : hc.cap s ((y + (-1:ℂ) • z) s) = 0 :=
    (congrArg (hc.cap s) h₂).trans (map_zero (hc.cap s))
  rw [h₃,zero_add] at h₁
  exact (congrArg (hc.cap t) (path_difference y z t)).symm.trans_le h₁

end CommonChart

/-- A graph wave with a classical source, which is the pair of the smooth function U at one time, is
the classical pair at every time, including both caps. -/
theorem classical_pair {a b Λ : ℝ} {N : NormalMetric a b Λ} {θ : Ioc (0:ℝ) 1}
    {y : C(Icc a b, Graph θ)} {F : HomForcing a b} {U : ℝ × Space → ℂ}
    (e : WaveEquation N (graphPosition N.lt.le y) (graphVelocity N.lt.le y) fun t => (F t).value)
    (hU : ContDiffOn ℝ ∞ U (strip a b)) (hF : ResidualClass N U F) (s : Icc a b)
    (h₁ : ((Graph.position (y s)).value : Space → ℂ) =ᵐ[volume] fun x => U (s,x))
    (h₂ : ((Graph.velocity (y s)).value : Space → ℂ) =ᵐ[volume] fun x => N.vel U (s,x))
    (t : Icc a b) : ((Graph.position (y t)).value : Space → ℂ) =ᵐ[volume] (fun x => U (t,x)) ∧
      ((Graph.velocity (y t)).value : Space → ℂ) =ᵐ[volume] fun x => N.vel U (t,x) := by
  have hp (r : Icc a b) : projIcc a b N.lt.le r = r := projIcc_val N.lt.le r
  obtain ⟨c,-⟩ := classical_agreement (graph_cauchy N.lt.le y) e.time e.box hU s.2
    (by rw [graphPosition,hp]; exact h₁) (by rw [graphVelocity,hp]; exact h₂)
    (hF.mono fun t ht => ht.symm)
  have d := c t t.2
  rw [graphPosition,graphVelocity,hp] at d
  exact d

end Chart
end Curvature.ProductSlab
