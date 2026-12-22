import Curvature.Calculus.ScalarBound
import Curvature.Geometry.CurvatureTensor
import Curvature.Geometry.VolumeRatio
import Curvature.Harmonic.Buffered.Coordinates
import Curvature.Introduction.End
import Curvature.Reduction.Size.Local

/-!
# Small maximal vacuum initial data

Part 7, `st:a30-small-data:definition` and `st:reduction:small-data`.
The two quadratic sizes use the completed volume on the whole label
manifold. The lower volume ratio is computed on its Borel metric balls.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Reduction

open Harmonic (X metricMatrix volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

namespace SmallData

variable (D : MaximalData) {q : ℕ}

abbrev R : Tensor.Field X D.M 0 4 := D.metric.curvatureTensor

abbrev K : Tensor.Field X D.M 0 2 := Tensor.ofFormField D.k

abbrev nablaK : Tensor.Field X D.M 0 3 :=
  Tensor.covariantDerivative Initial.basis D.metric.toSmoothMetric (K D)

/-- The first lower slot is the differentiating direction. -/
theorem derivative {χ : OpenPartialHomeomorph D.M X} (hχ : χ ∈ maximalAtlas I ∞ D.M)
    {x : X} (hx : x ∈ χ.target) (a i j : Fin 3) :
    Tensor.inChart Initial.basis χ (nablaK D) Fin.elim0 ![a,i,j] x =
      Extension.Ball.Density.D₁ (metricMatrix χ D.k) x a i j -
        ((∑ b, RicciCoordinates.Γ (metricMatrix χ D.g) b a i x * metricMatrix χ D.k x b j) +
         ∑ b, RicciCoordinates.Γ (metricMatrix χ D.g) b a j x * metricMatrix χ D.k x i b) :=
  Harmonic.Buffered.nabla_coord hχ D.regular D.metric hx a i j

def size (F : Tensor.Field X D.M 0 q) : ℝ≥0∞ :=
  eLpNorm (α := D.metric.spatialSpace b₃) (fun x => D.metric.tensorNorm (F x)) 2
    (D.metric.spatialVolume b₃)

theorem size_eq_tensorLp (F : Tensor.Field X D.M 0 q) :
    size D F = D.metric.tensorLp b₃ 2 univ F :=
  (D.metric.scalarLp_univ b₃ 2 (fun x => D.metric.tensorNorm (F x))).symm

theorem size_formula (F : Tensor.Field X D.M 0 q) :
    size D F = (∫⁻ x, ENNReal.ofReal (D.metric.tensorNorm (F x)^2)
      ∂D.metric.spatialVolume b₃) ^ (1/2:ℝ) := by
  simpa only [size, Nat.cast_ofNat, sq_abs] using
    Introduction.natural_size (D.metric.spatialVolume b₃) (fun x => D.metric.tensorNorm (F x))
      (show (2:ℕ) ≠ 0 by decide)

/-- Smoothness and the two volume conventions, before assuming finiteness. -/
structure SizeFacts (F : Tensor.Field X D.M 0 q) : Prop where
  regular : Tensor.RegularOn Initial.basis ∞ F univ
  entries : Size.Entries I (id : D.M → D.M) Initial.basis F
  completed_entries : Size.Entries (M := D.M) (X := D.metric.spatialSpace b₃) I id Initial.basis F
  continuous : Continuous (fun x => D.metric.tensorNorm (F x))
  measurable : Measurable (fun x => ENNReal.ofReal (D.metric.tensorNorm (F x)^2))
  completed : size D F = (∫⁻ x, ENNReal.ofReal (D.metric.tensorNorm (F x)^2)
      ∂D.metric.spatialVolume b₃) ^ (1/2:ℝ)
  borel : size D F = (∫⁻ x, ENNReal.ofReal (D.metric.tensorNorm (F x)^2)
      ∂volumeMeasure D.metric) ^ (1/2:ℝ)
  eq_tensorL2 : size D F = D.metric.tensorL2 F

theorem size_facts {F : Tensor.Field X D.M 0 q}
    (hF : Tensor.RegularOn Initial.basis ∞ F univ) : SizeFacts D F := by
  have he : Size.Entries I (id : D.M → D.M) Initial.basis F :=
    fun a i => (BorelNorm.continuous_components continuous_id hF.coarea a i).measurable
  have hL : size D F = D.metric.tensorL2 F :=
    (size_eq_tensorLp D F).trans (D.metric.tensorLp_two_eq_tensorL2 hF.coarea)
  refine ⟨hF, he, ?_, D.metric.continuous_tensorNorm_regular hF.coarea,
    D.metric.measurable_tensorNorm_sq hF.coarea, size_formula D F,
    hL.trans (D.metric.tensorL2_formula F), hL⟩
  intro a i
  have hm := (measurePreserving_from_completion (volumeMeasure D.metric)).measurable
  have hi : Measurable (fun x : {x : D.metric.spatialSpace b₃ // (x : D.M) ∈
      (extChartAt I a).source} => (⟨x.val,x.property⟩ : (extChartAt I a).source)) :=
    (hm.comp measurable_subtype_coe).subtype_mk
  exact (he a i).comp hi

theorem conventions : SizeFacts D (R D) ∧ SizeFacts D (K D) ∧ SizeFacts D (nablaK D) :=
  ⟨size_facts D (D.metric.smooth_curvatureTensor Initial.basis), size_facts D D.k_regular,
    size_facts D (Tensor.smooth_covariantDerivative D.metric.toSmoothMetric isOpen_univ
      D.k_regular)⟩

theorem radius_iff :
    ENNReal.ofReal (1/2) ≤ volumeRadius D.metric 1 ↔
      ∀ p : D.M, ∀ ρ ∈ Ioc (0:ℝ) 1, ENNReal.ofReal (1/2 * ρ^3) ≤
        volumeMeasure D.metric {x | D.metric.dist p x < ρ} := by
  rw [volumeRadius.ofReal_le_iff D.metric (by norm_num)]
  simp only [D.metric.spatialBall_connected]

end SmallData

open SmallData

/-- Smallness at the prescribed real size, with a single end chart
witnessing both full exterior Sobolev conditions. -/
structure SmallData (D : MaximalData) (ε : ℝ) : Prop where
  af : D.AsymptoticallyFlat
  pos : 0 < ε
  one : ε ≤ 1
  riem : size D (R D) ≤ ENNReal.ofReal ε
  second : size D (K D) + size D (nablaK D) ≤ ENNReal.ofReal ε
  volume : ENNReal.ofReal (1/2) ≤ volumeRadius D.metric 1

namespace SmallData

variable {D : MaximalData} {ε : ℝ}

theorem finite (h : SmallData D ε) :
    size D (R D) < ⊤ ∧ size D (K D) < ⊤ ∧ size D (nablaK D) < ⊤ :=
  ⟨h.riem.trans_lt ENNReal.ofReal_lt_top,
    (le_self_add.trans h.second).trans_lt ENNReal.ofReal_lt_top,
    (le_add_self.trans h.second).trans_lt ENNReal.ofReal_lt_top⟩

theorem iff_borel :
    SmallData D ε ↔ D.AsymptoticallyFlat ∧ 0 < ε ∧ ε ≤ 1 ∧
      D.metric.tensorL2 (R D) ≤ ENNReal.ofReal ε ∧
      D.metric.tensorL2 (K D) + D.metric.tensorL2 (nablaK D) ≤ ENNReal.ofReal ε ∧
      ∀ p : D.M, ∀ ρ ∈ Ioc (0:ℝ) 1, ENNReal.ofReal (1/2 * ρ^3) ≤
        volumeMeasure D.metric {x | D.metric.dist p x < ρ} := by
  obtain ⟨hR,hK,hD⟩ := conventions D
  rw [← hR.eq_tensorL2, ← hK.eq_tensorL2, ← hD.eq_tensorL2, ← radius_iff]
  exact ⟨fun h => ⟨h.af,h.pos,h.one,h.riem,h.second,h.volume⟩,
    fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩⟩

end SmallData
end Curvature.Reduction
