import Curvature.ProductSlab.WaveTransfer.Paths

/-!
# The Cauchy maps in the intrinsic cap norms

Proposition `st:homrestart:wave-transfer:maps`. If `C_U²C_I'α ≤ 1/2`, the bounded extensions of the
core maps `(Pf,TPf)` and `□Pf` are impulse data with the cap and source norms of the core data. The
comparison operators are `B_s = A(0)⁻¹U(0,s)`, since `A(s)B_s - 1 = (A(s) - U(s,0)A(0))B_s` has norm
at most `C_UαC_I'C_U ≤ 1/2` at the cap s.
-/

open Filter MeasureTheory Module Set TopologicalSpace Manifold IsManifold
open scoped ContDiff Distributions LineDeriv Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Impulse (CapNorm ShortChart SmoothPair capOpNorm capOpNorm_le capOpNorm_least halfWave
  spectralWeight)
open Optical.NormalizedPhase.Interval
open Restart.Completed (Graph HomOne)
open Strichartz (boxD partialD)
open Strichartz.FixedFace (WaveData box_wave partial_time)
open Wave.Normal

variable {S : ℝ} {D : Data S} {Λ K ε M η : ℝ} {h : WaveData D Λ K ε M η} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X]

local notation "i₀" => @zeroCap S D

namespace CoreData

variable (P : CoreData h X) {k : X} {f : Space → ℂ × ℂ}

/-- The position `Pk` as a distribution on the open slab, complex linear in k. -/
def position : X →ₗ[ℂ] 𝓓'(openStrip 0 S, ℂ) :=
  (positionDist D.pos.le).comp (P.path : X →ₗ[ℂ] C(Icc (0:ℝ) S, Graph (chartWeight η)))

theorem position_apply (k : X) :
    P.position k = stripDist 0 S (graphPosition D.pos.le (P.path k)) := rfl

theorem C_I_nonneg : 0 ≤ P.C_I := Impulse.capOpNorm_nonneg _ _

theorem C_I_le (y : Graph (chartWeight η)) : ‖P.A₀.symm y‖ ≤ P.C_I * h.chart.cap i₀ y :=
  capOpNorm_le (one_le_capEquivalence _ _ _) (h.chart.cap_equiv i₀)
    (P.A₀.symm : Graph (chartWeight η) →L[ℂ] X) y

/-- The comparison operator `B_s = A(0)⁻¹U(0,s)`. -/
def compare (s : Icc (0:ℝ) S) : Graph (chartWeight η) ≃L[ℂ] X :=
  (h.chart.graphEvolution i₀ s).trans P.A₀.symm

theorem compare_le (s : Icc (0:ℝ) S) (y : Graph (chartWeight η)) :
    ‖P.compare s y‖ ≤ P.C_I * cauchyConstant K * h.chart.cap s y := by
  refine (P.C_I_le (h.chart.graphEvolution i₀ s y)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.chart.evolution_cap h.weight_pos i₀ s y) P.C_I_nonneg

/-- `U(s,0)A(0)B_s = 1`. -/
theorem compare_inverse (s : Icc (0:ℝ) S) (y : Graph (chartWeight η)) :
    h.chart.graphEvolution s i₀ (P.A₀ (P.compare s y)) = y := by
  have h₁ : P.A₀ (P.compare s y) = h.chart.graphEvolution i₀ s y := P.A₀.apply_symm_apply _
  rw [h₁]
  exact (h.chart.graph_determined.isEvolution.comp_apply s i₀ s y).trans
    (h.chart.graph_determined.isEvolution.self_apply s y)

theorem compare_close (hs : cauchyConstant K ^ 2 * P.C_I * P.α ≤ 1 / 2) (s : Icc (0:ℝ) S)
    (y : Graph (chartWeight η)) :
    h.chart.cap s (P.path (P.compare s y) s - y) ≤ 1 / 2 * h.chart.cap s y := by
  have h₁ := P.path_compare s (P.compare s y)
  rw [P.compare_inverse s y] at h₁
  have hC := h.chart.cauchy_nonneg
  have h₂ := mul_le_mul_of_nonneg_left ((P.weight_le_norm (P.compare s y)).trans (P.compare_le s y))
    (mul_nonneg hC P.α_nonneg)
  refine h₁.trans (h₂.trans ?_)
  calc cauchyConstant K * P.α * (P.C_I * cauchyConstant K * h.chart.cap s y) =
        cauchyConstant K ^ 2 * P.C_I * P.α * h.chart.cap s y := by ring
    _ ≤ 1 / 2 * h.chart.cap s y := mul_le_mul_of_nonneg_right hs (apply_nonneg _ _)

/-- The impulse data of the core data, with `C_R = α/η`, the constant `C_U = 3C_f` and
`M_A = C_U(‖A(0)‖_{X→(*,0)} + α)`. -/
def impulse {N : ℝ} (H : ShortChart D Λ K ε M η N)
    (hs : cauchyConstant K ^ 2 * P.C_I * P.α ≤ 1 / 2) :
    Impulse.Data H.slab (chartWeight η) X where
  cap := h.chart.cap
  M := capEquivalence D D.full Λ
  one_le_M := one_le_capEquivalence _ _ _
  cap_norm := h.chart.cap_equiv
  src := h.chart.srcNorm
  Q := √2 * Λ ^ (5/4:ℝ)
  one_le_Q := h.chart.srcNorm_equiv.1
  src_norm := h.chart.srcNorm_equiv.2
  src_cut := h.chart.srcNorm_cut
  spectral := P.spectral
  spectral_injective := P.spectral_injective
  dominated := P.dominated
  A₀ := P.A₀
  core_mem := P.core_mem
  core_dense := P.core_dense
  P := P.position
  path := P.path
  source := P.R
  position _ := rfl
  velocity k := (P.path_equation k).time
  residual k := (P.path_equation k).box
  initial := P.path_zero
  core_path _ _ hf he := P.path_core hf he
  core_source _ _ hf he := P.R_core hf he
  C_R := P.α / η
  C_R_nonneg := div_nonneg P.α_nonneg h.weight_pos.le
  source_le k := by
    rw [h.chart_constants.1,div_mul_cancel₀ _ h.weight_pos.ne']
    exact P.R_le k
  M_A := P.pathConstant
  M_A_nonneg := P.pathConstant_nonneg
  path_le := P.path_le
  C_U := cauchyConstant K
  one_le_C_U := one_le_cauchy h.cut.one_le
  B := P.compare
  B_le := P.compare_le
  B_close := P.compare_close hs

end CoreData
end Curvature.ProductSlab
