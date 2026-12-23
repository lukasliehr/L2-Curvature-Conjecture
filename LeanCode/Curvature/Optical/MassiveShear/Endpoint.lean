import Curvature.Optical.MassiveShear.Differentiation.Equation
import Curvature.Optical.MassiveShear.Endpoint.PairNorm
import Curvature.Optical.MassiveShear.Endpoint.Source

/-!
# Pointwise estimate by averaging each input band

Lemma `st:fd116-2:endpoint`. The bands of `F_τ` are summable in `L²_y`, uniformly over the cuts. On
each band the shifted inverse is bounded into `L^∞` with a constant which does not depend on the
frequency. The bound of `d_Pτ` in `L²(P_t)`, of `U` in `H¹(P_t)` and of `U` in `L^∞(P_t)` by `Cη`
holds on every cut, the time caps included, and pointwise for every continuous representative.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open Heat.Parameter (Time)
open Massive (Area W₂ block₂ clifford₂)
open Massive.Graph (read graphCost graphCost_one)
open Sharp (X)

attribute [local instance] InnerProductSpace.complexToReal

section Graph

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (B : Massive.Block W) (P : Massive.Plane)

/-- The norm of `H¹(P)` of an area class, infinite off the domain of the closed gradient. -/
def graphSize (z : Area P W) : ℝ≥0∞ :=
  ⨅ u : {u : B.gradGraph P // B.include₁ P u = z}, ‖u.val‖ₑ

variable {B P} in
theorem graphSize_le {u : B.gradGraph P} {z : Area P W} (h : B.include₁ P u = z) :
    graphSize B P z ≤ ‖u‖ₑ :=
  iInf_le (fun u : {u : B.gradGraph P // B.include₁ P u = z} => ‖u.val‖ₑ) ⟨u,h⟩

variable {B P} in
/-- On the domain this is the graph norm `(‖u‖² + ‖∇u‖²)^{1/2}`. -/
theorem graphSize_eq (hB : B.Metric) (u : B.gradGraph P) :
    graphSize B P (B.include₁ P u) = ‖u‖ₑ := by
  refine le_antisymm (graphSize_le rfl) (le_iInf fun w => ?_)
  rw [B.include₁_injective P hB w.property]

end Graph

/-- The constant of the endpoint estimate. It depends on `K` and the fixed profiles only. -/
def endpointCost {K : ℝ} (T : Thresholds K) (prof : Heat.Profiles) : ℝ :=
  (2 + 2 * graphCost T.C + Endpoint.bandCost T.C T.B) * |expansionCost K prof| + 1

theorem endpointCost_pos {K : ℝ} (T : Thresholds K) (prof : Heat.Profiles) :
    0 < endpointCost T prof := by
  have h₁ : 0 ≤ graphCost T.C := zero_le_one.trans graphCost_one
  have h₂ := (Endpoint.bandCost_pos T.C T.B).le
  unfold endpointCost
  positivity

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere) (t : Time S)

/-- The sum `‖d_Pτ(t)‖₂ + ‖U(t)‖_{H¹(P_t)} + ‖U(t)‖_{L^∞(P_t)}` on a cut. -/
def endpointSize : ℝ≥0∞ :=
  (D.face v θ).leaf 2 (D.mag θ (D.expansionGradient θ)) t.val +
    graphSize block₂ (D.cut v θ t) (D.solution v θ t) +
      eLpNorm (D.solution v θ t) ⊤ (D.cut v θ t).area

include D in
private theorem cost_nonneg : 0 ≤ expansionCost K prof :=
  mul_nonneg (zero_le_one.trans (Massive.heatCost_one _ _ _)) D.K_pos.le

/-- The sectional bound of `d_Pτ`. -/
theorem expansion_leaf : (D.face v θ).leaf 2 (D.mag θ (D.expansionGradient θ)) t.val ≤
    ENNReal.ofReal (2 * expansionCost K prof * η) := by
  obtain ⟨χ,-⟩ := Sharp.cutoff_exists
  obtain ⟨a,ha,hb⟩ := D.expansion_bands v θ χ
  have h₁ : ‖a t‖ₑ ≤ ENNReal.ofReal (expansionCost K prof * η) :=
    ((Sharp.realProject_hasSum χ (a t)).enorm_le_of_bounded ENNReal.summable.hasSum
      fun _ => le_rfl).trans (hb t)
  have h₂ : (D.face v θ).leaf 2 (D.mag θ (D.expansionGradient θ)) t.val =
      eLpNorm (fun y => (D.face v θ).comp (D.expansionGradient θ) (t.val,y)) 2
        (D.cut v θ t).area :=
    eLpNorm_congr_norm_ae (.of_forall fun y =>
      (Real.norm_of_nonneg (D.phase.size_nonneg _)).trans
        ((D.face v θ).norm_comp (z := (t.val,y))
          (ClosedData.mem (p := (t.val,y)) t.property) _).symm)
  have h₃ : ENNReal.ofReal (√2) ≤ ENNReal.ofReal 2 :=
    ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left two_pos.le).mpr (by norm_num))
  rw [h₂]
  refine ((Sharp.Frame.leaf_two (D.plane v θ t).plane _).1.trans (mul_le_mul' h₃ ?_)).trans_eq
    (((mul_assoc (2:ℝ) (expansionCost K prof) η).symm ▸
      (ENNReal.ofReal_mul (q := expansionCost K prof * η) two_pos.le).symm))
  rw [eLpNorm_congr_ae (ha t).symm,← Lp.enorm_def]
  exact h₁

/-- The source class is bounded in area `L²` by its bands. -/
theorem source_norm : ‖D.sourceClass v θ t‖ ≤ 2 * (expansionCost K prof * η) := by
  obtain ⟨χ,-⟩ := Sharp.cutoff_exists
  have h₀ : 0 ≤ expansionCost K prof * η := mul_nonneg D.cost_nonneg D.size.1
  have h₁ : ‖read (D.plane v θ t) (D.sourceClass v θ t)‖ₑ ≤
      ENNReal.ofReal (expansionCost K prof * η) :=
    ((Sharp.project_hasSum χ _).enorm_le_of_bounded ENNReal.summable.hasSum
      fun _ => le_rfl).trans (D.source_bands v θ χ t)
  rw [← ofReal_norm] at h₁
  have h₂ := Massive.Graph.unread_le (D.plane v θ t)
    (read (D.plane v θ t) (D.sourceClass v θ t))
  rw [ContinuousLinearEquiv.symm_apply_apply] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal_iff h₀).mp h₁) two_pos.le)

/-- The bound of the solution in `H¹(P_t)`. -/
theorem solution_graph : ∃ u : block₂.gradGraph (D.cut v θ t),
    block₂.include₁ (D.cut v θ t) u = D.solution v θ t ∧
      ‖u‖ ≤ 2 * graphCost T.C * expansionCost K prof * η := by
  have hG : 0 ≤ graphCost T.C := zero_le_one.trans graphCost_one
  have h₁ : graphCost T.C * ‖D.sourceClass v θ t‖ ≤
      2 * graphCost T.C * expansionCost K prof * η :=
    (mul_le_mul_of_nonneg_left (D.source_norm v θ t) hG).trans_eq (by ring)
  exact (D.inverse_bound v θ t (D.sourceClass v θ t)).imp fun _ hu => ⟨hu.1,hu.2.trans h₁⟩

/-- The bound of the solution in `L^∞(P_t)`, from the sum of the frequency bands. -/
theorem solution_top : eLpNorm (D.solution v θ t) ⊤ (D.cut v θ t).area ≤
    ENNReal.ofReal (Endpoint.bandCost T.C T.B * expansionCost K prof * η) := by
  obtain ⟨χ,-⟩ := Sharp.cutoff_exists
  obtain ⟨M,hM⟩ := T.second (D.plane v θ t) D.small_c
  have h₁ : M.pivotInverse M.plus (D.sourceClass v θ t) = D.solution v θ t :=
    D.inverse_unique v θ (hM.graph.inverse M.plus _).1
  have h₂ := (Endpoint.inverse_top χ hM (D.sourceClass v θ t)).trans
    (mul_le_mul_right (D.source_bands v θ χ t) _)
  rwa [h₁,← ENNReal.ofReal_mul (Endpoint.bandCost_pos _ _).le,← mul_assoc] at h₂

/-- The three norms on every cut are at most `Cη`. -/
theorem endpointSize_le :
    D.endpointSize v θ t ≤ ENNReal.ofReal (endpointCost T prof * η) := by
  have hc := D.cost_nonneg
  have hη := D.size.1
  have hG : 0 ≤ graphCost T.C := zero_le_one.trans graphCost_one
  have hB := (Endpoint.bandCost_pos T.C T.B).le
  obtain ⟨u,hu,hb⟩ := D.solution_graph v θ t
  have h₁ : graphSize block₂ (D.cut v θ t) (D.solution v θ t) ≤
      ENNReal.ofReal (2 * graphCost T.C * expansionCost K prof * η) := by
    refine (graphSize_le hu).trans ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hb
  refine (add_le_add (add_le_add (D.expansion_leaf v θ t) h₁) (D.solution_top v θ t)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [endpointCost,abs_of_nonneg hc]
  nlinarith only [hη]

variable {D v θ t} in
/-- The supremum bound holds at every point for every continuous representative. -/
theorem Represents.bound {u : X → W₂} (hu : D.Represents v θ t u) (y : X) :
    ‖u y‖ ≤ endpointCost T prof * η := by
  have h₀ : 0 ≤ endpointCost T prof * η := mul_nonneg (endpointCost_pos T prof).le D.size.1
  have h₁ : eLpNorm u ⊤ (D.cut v θ t).area ≤ ENNReal.ofReal (endpointCost T prof * η) := by
    rw [← eLpNorm_congr_ae hu.ae]
    exact le_add_self.trans (D.endpointSize_le v θ t)
  have h₂ : ∀ᵐ y ∂(D.cut v θ t).area, ‖u y‖ ≤ endpointCost T prof * η := by
    have h₃ : ∀ᵐ y ∂(D.cut v θ t).area, ‖u y‖ₑ ≤ eLpNormEssSup u (D.cut v θ t).area :=
      ae_le_eLpNormEssSup
    filter_upwards [h₃] with y hy
    rw [← eLpNorm_exponent_top] at hy
    have h₄ := hy.trans h₁
    rwa [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff h₀] at h₄
  have h₃ : {y | endpointCost T prof * η < ‖u y‖} = ∅ :=
    (isOpen_lt continuous_const hu.continuous.norm).eq_empty_of_measure_zero
      (μ := (D.cut v θ t).area) (by simpa only [ae_iff,not_le] using h₂)
  exact not_lt.mp fun h => (Set.eq_empty_iff_forall_notMem.mp h₃ y) h

end Prepared

/-- Lemma `st:fd116-2:endpoint`. One constant for `K` and the profiles bounds the three norms on
all cuts of all prepared families, and every continuous representative at every point. -/
theorem endpoint {K : ℝ} (T : Thresholds K) (prof : Heat.Profiles) : ∃ C : ℝ, 0 < C ∧
    ∀ {S h η : ℝ} (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere),
      (∀ t : Time S, MemLp (fun y => D.source v θ (t.val,y)) 2 (D.cut v θ t).area) ∧
      (⨆ t : Time S, D.endpointSize v θ t) ≤ ENNReal.ofReal (C*η) ∧
      ∀ (t : Time S) (u : X → W₂), D.Represents v θ t u → ∀ y, ‖u y‖ ≤ C*η :=
  ⟨endpointCost T prof,endpointCost_pos T prof,fun D v θ => ⟨D.source_square v θ,
    iSup_le (D.endpointSize_le v θ),fun _ _ hu => hu.bound⟩⟩

end Curvature.Optical.MassiveShear
