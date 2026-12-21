import Curvature.Registration.Global.Improvement.Constants
import Curvature.Introduction.Development.PhysicalLow.Intrinsic
import Curvature.Regional.Atoms.Multiplier

/-!
# From squared curvature to the full intrinsic estimate

Proposition 120.26 (`st:global-maximal:improvement`). Apply the div-curl
estimate on a singleton window with the actual curvature as threshold.
This uses (L) at that time and includes vanishing curvature.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Global.Scales

open Harmonic (X)
open Temporal (Leaf)
open Extension.Classical (Choices Setup)
local notation "S₃" => 𝓘(ℝ,X)
universe u v w z a b

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ}
    (S : Scales.{u,v,w,z,a,b} s cStar Cext M η)

variable {E : Type v} {H : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I Y}
    {t : Y → ℝ} {ι : D.M → Y} {F : ℝ × D.M → Y}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)


structure Bounds (b : J) : Prop where
  curvature : d.curvatureSize b ≤ ENNReal.ofReal S.CR * d.curvatureSize ⟨0,J.zero⟩
  volume : ENNReal.ofReal S.CV⁻¹ * volumeRadius D.metric 1 ≤ d.radius b
  intrinsic : d.lowOrder b ≤ ENNReal.ofReal (11*S.CR) * d.curvatureSize ⟨0,J.zero⟩
  finite : d.curvatureSize b < ⊤ ∧ d.radius b < ⊤ ∧ d.lowOrder b < ⊤

theorem curvature_of_square {x y : ℝ≥0∞}
    (h : x^2 ≤ ENNReal.ofReal S.F.CE * S.F.N * y^2) :
    x ≤ ENNReal.ofReal S.CR * y := by
  apply Regional.le_of_square
  have he := ENNReal.ofReal_le_ofReal S.CR_sq
  rw [ENNReal.ofReal_mul S.F.CE_pos.le,ENNReal.ofReal_natCast,ENNReal.ofReal_pow S.CR_pos.le] at he
  rw [mul_pow]
  exact h.trans (mul_le_mul_left he _)

theorem low_order (hL : d.ConditionL) (b : J)
    (hp : d.Provisional K v₀ (Icc ⟨0,J.zero⟩ b)) :
    d.lowOrder b ≤ 11 * d.curvatureSize b := by
  have hb : (⟨0,J.zero⟩ : J) ≤ b := J.nonneg b.property
  obtain ⟨hk,hv⟩ := hp.bound b (right_mem_Icc.mpr hb)
  have hc := hk.trans_lt ENNReal.ofReal_lt_top
  have h : d.Provisional (d.curvatureSize b).toReal v₀ {b} := by
    refine ⟨ENNReal.toReal_nonneg,hp.positive,?_⟩
    rintro _ rfl
    exact ⟨(ENNReal.ofReal_toReal hc.ne).ge,hv⟩
  have he := d.lowOrder_bound h b (mem_singleton b) (hL b).1.2
  rwa [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 11),ENNReal.ofReal_toReal hc.ne,
    ENNReal.ofReal_ofNat] at he

theorem bounds_of_pair (hL : d.ConditionL) (b : J)
    (hp : d.Provisional K v₀ (Icc ⟨0,J.zero⟩ b))
    (hc : d.curvatureSize b ≤ ENNReal.ofReal S.CR * d.curvatureSize ⟨0,J.zero⟩)
    (hv : ENNReal.ofReal S.CV⁻¹ * volumeRadius D.metric 1 ≤ d.radius b) :
    S.Bounds d b := by
  have hb : (⟨0,J.zero⟩ : J) ≤ b := J.nonneg b.property
  have hk := (hp.bound b (right_mem_Icc.mpr hb)).1.trans_lt ENNReal.ofReal_lt_top
  have hl := low_order d hL b hp
  refine ⟨hc,hv,hl.trans ?_,hk,(d.radius_upper b).2.1,hl.trans_lt ?_⟩
  · rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 11),ENNReal.ofReal_ofNat,mul_assoc]
    exact mul_le_mul_right hc _
  · exact ENNReal.mul_lt_top (by norm_num) hk

theorem initial_bounds (hL : d.ConditionL)
    (hp : d.Provisional K v₀ (Icc ⟨0,J.zero⟩ ⟨0,J.zero⟩)) :
    S.Bounds d ⟨0,J.zero⟩ := by
  refine S.bounds_of_pair d hL _ hp ?_ ?_
  · exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr S.CR_ge)
  · rw [d.initial_radius]
    exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ S.CV_ge))

end Curvature.Registration.Global.Scales
