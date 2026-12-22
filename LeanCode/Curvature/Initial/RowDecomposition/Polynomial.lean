import Curvature.Initial.RowDecomposition.Basic
import Curvature.Initial.CapIncrements
import Curvature.Initial.CompactPair.Basic
import Curvature.Initial.RowRegular.Geometry

/-!
# Measurable and bounded direction polynomials

Spatial coefficients need only be bounded Borel. Use the actual cap
coordinate image to obtain one uniform value bound from the disk
estimate, and extend the polynomial by zero where the two normals
are parallel.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowDecomposition
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Rows (Side Kind Low High)
open Rows.Side Rows.Kind
open Sobolev (classicalGradient axis)
open RowFields (weight factor low high scaled frozen increment side symbol)
open CapIncrements (evaluate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open CompactPair (Domain)

def qBound {Q : Rows.Value} (hq : Rows.Polynomial Q) (c C₁ c₀ c₁ c₂ : ℝ) :=
  (CapIncrements.increments hq c C₁ c₀ c₁ c₂).choose

theorem qBound_one {Q : Rows.Value} (hq : Rows.Polynomial Q) (c C₁ c₀ c₁ c₂ : ℝ) :
    1 ≤ qBound hq c C₁ c₀ c₁ c₂ :=
  (CapIncrements.increments hq c C₁ c₀ c₁ c₂).choose_spec.1

variable (P : Pair) {Q : Rows.Value} (hq : Rows.Polynomial Q)

theorem q_le (hn : CapTests.NormalHessian P.G P.C₁) {w z : Sphere}
    (hw : w ∈ P.pair.left.cap) (hz : z ∈ P.pair.right.cap) (x : Ambient) :
    ‖evaluate Q P x one_pos one_pos w z‖ ≤ qBound hq P.caps.c P.C₁ P.c₀ P.c₁ P.c₂ := by
  let b := CapArea.frame P.pair.left.center
  have he := ((CapIncrements.increments hq P.caps.c P.C₁ P.c₀ P.c₁ P.c₂).choose_spec.2
    P rfl rfl rfl rfl rfl hn x one_pos one_pos).1 b z hz
  obtain ⟨y,hy,rfl⟩ := (show w ∈ CapIncrements.omega P.caps b ''
      closedBall (0:CapArea.Plane) P.caps.c by rw [CapIncrements.omega_image]; exact hw)
  exact he.coefficient.value y hy

private def n (s : Side) (t : Domain) := P.G.N (RowFields.angle t.2.1 t.2.2 s) t.1
private def cosine (t : Domain) := P.G.s t.2.1 t.2.2 t.1
private def sine (t : Domain) := P.G.h t.2.1 t.2.2 t.1

private theorem n_continuous (s : Side) : Continuous (n P s) := by
  have hl : Continuous (fun t : Domain => (t.1,t.2.1)) := continuous_fst.prodMk continuous_snd.fst
  have hr : Continuous (fun t : Domain => (t.1,t.2.2)) := continuous_fst.prodMk continuous_snd.snd
  have hn : Continuous (fun z : Ambient × Sphere => P.G.N z.2 z.1) :=
    (RowRegular.normal_smooth P).continuous
  cases s <;> unfold n <;> simp only [RowFields.angle]
  · simpa only [Function.comp_def] using! hn.comp hl
  simpa only [Function.comp_def] using! hn.comp hr

private theorem cosine_continuous : Continuous (cosine P) := by
  have hm := continuousOn_univ.mp P.G.metric.dot_regular.continuousOn
  exact ((hm.comp continuous_fst).clm_apply (n_continuous P left)).clm_apply
    (n_continuous P right)

private theorem sine_continuous : Continuous (sine P) :=
  continuous_const.sub ((cosine_continuous P).pow 2)

private def gen : Rows.Variable → Domain → ℝ
  | .d, _ => P.d
  | .s, t => cosine P t
  | .S, t => (1 - cosine P t) / P.d^2
  | .H, t => sine P t / P.d^2
  | .invH, t => (sine P t / P.d^2)⁻¹
  | .normal s i, t => n P s t i
  | .R i, t => (P.d⁻¹ • (n P left t - n P right t)) i
  | .U left i, t => (P.d⁻¹ • (n P right t - cosine P t • n P left t)) i
  | .U right i, t => (P.d⁻¹ • (n P left t - cosine P t • n P right t)) i
  | .metric i j, t => P.G.g t.1 i j
  | .inverse i j, t => (P.G.g t.1)⁻¹ i j

private theorem gen_measurable (v : Rows.Variable) : Measurable (gen P v) := by
  have h := cosine_continuous P
  have hg := sine_continuous P
  have he := n_continuous P
  have hr := he right
  have hl := he left
  cases v with
  | d => exact measurable_const
  | s => exact h.measurable
  | S => exact ((continuous_const.sub h).div_const _).measurable
  | H => exact (hg.div_const _).measurable
  | invH => exact (hg.div_const _).measurable.inv
  | normal s i => exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (he s)).measurable
  | R i => exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((hl.sub hr).const_smul P.d⁻¹)).measurable
  | U s i =>
    cases s
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((hr.sub (h.smul hl)).const_smul P.d⁻¹)).measurable
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((hl.sub (h.smul hr)).const_smul P.d⁻¹)).measurable
  | metric i j => exact ((RicciCoordinates.coord i j).continuous.comp
      (P.metric_smooth.continuous.comp continuous_fst)).measurable
  | inverse i j => exact ((RicciCoordinates.coord i j).continuous.comp
      ((Parabolic.Graph.inverse_smooth P.metric_smooth P.G.positive).continuous.comp
        continuous_fst)).measurable

private theorem gen_eq (v : Rows.Variable) (t : Domain) (h : 0 < sine P t) :
    v.eval ⟨Rows.onCaps P t.2.1 t.2.2 one_pos one_pos,t.1,⟨mem_univ _,h⟩⟩ = gen P v t := by
  cases v with
  | normal s i | U s i => cases s <;> rfl
  | _ => rfl

private theorem transfer {f g : Domain → ℂ} (h : Measurable f) (he : ∀ t, f t = g t) :
    Measurable g := (funext he : f = g) ▸ h

include hq in
theorem q_measurable :
    Measurable (fun t : Domain => evaluate Q P t.1 one_pos one_pos t.2.1 t.2.2) := by
  have hh : MeasurableSet {t | 0 < sine P t} :=
    measurableSet_lt measurable_const (sine_continuous P).measurable
  induction hq with
  | gen v =>
    refine transfer (Measurable.indicator (Complex.measurable_ofReal.comp (gen_measurable P v)) hh) ?_
    intro t
    by_cases ht : 0 < sine P t
    · rw [indicator_of_mem (show t ∈ {t | 0 < sine P t} from ht),evaluate,
        dif_pos (show 0 < P.G.h t.2.1 t.2.2 t.1 from ht)]
      rw [gen_eq P v t ht]
      rfl
    rw [indicator_of_notMem (show t ∉ {t | 0 < sine P t} from ht),evaluate,
      dif_neg (show ¬0 < P.G.h t.2.1 t.2.2 t.1 from ht)]
  | coeff f hf _ =>
    refine transfer ((hf.comp measurable_fst).indicator hh) ?_
    intro t
    by_cases ht : 0 < sine P t
    · rw [indicator_of_mem (show t ∈ {t | 0 < sine P t} from ht),evaluate,
        dif_pos (show 0 < P.G.h t.2.1 t.2.2 t.1 from ht)]
      rfl
    rw [indicator_of_notMem (show t ∉ {t | 0 < sine P t} from ht),evaluate,
      dif_neg (show ¬0 < P.G.h t.2.1 t.2.2 t.1 from ht)]
  | add h₁ h₂ ih₁ ih₂ =>
    refine transfer (ih₁.add ih₂) fun t => ?_
    by_cases ht : 0 < P.G.h t.2.1 t.2.2 t.1 <;> simp [evaluate,ht]
  | mul h₁ h₂ ih₁ ih₂ =>
    refine transfer (ih₁.mul ih₂) fun t => ?_
    by_cases ht : 0 < P.G.h t.2.1 t.2.2 t.1 <;> simp [evaluate,ht]

end Curvature.Initial.RowDecomposition
