import Curvature.WaveAtlas.Local.Basic

/-!
# Geometric data of each normal map at time zero

For `st:fd203-3:local` and `st:fd203-3:product` the wave and
product labels agree initially. The wave normal has lapse one
and zero spatial velocity there. Its geometric second form is
the signed form stored by the filled patch.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas
open Harmonic (X)
open Einstein (point spacetime spacePart metric Sym)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

namespace Patch
open Matrix
open Sobolev (axis)
open Einstein.CanonicalData (Field sliceIn g₀)
open Einstein.Iteration (openSlab isOpen_openSlab)
variable {Λ T J : ℝ} {Ω : Set X} {h k : Field} {G : Einstein.X → Sym 4}
    (P : Patch Λ T J Ω h k G) {t : ℝ} {x y : X}

include P

theorem form_setting : Forms.Setting (2*Λ) J (openSlab (2*T)) G :=
  Forms.of_operator P.flow_setting.bound P.bound (isOpen_openSlab _) P.smooth P.region
    P.first_operator

theorem zero_mem (x : X) : point 0 x ∈ openSlab (2*T) :=
  ⟨neg_neg_of_pos (by linarith [P.time.1] : 0 < 2*T),show (0:ℝ) < 2*T by linarith [P.time.1]⟩

theorem initial_inverse (x : X) :
    (G (point 0 x)).val⁻¹ = Einstein.block (-1) 0 0
      (Einstein.CanonicalData.symmetrize (h x)).val⁻¹ := by
  have he := (P.data x (P.zero_mem x)).1
  have hh := ((Einstein.canonical P.flow_setting.bound).signature (P.region (P.zero_mem x))).2.2.2
  rw [he] at hh ⊢
  exact Einstein.CanonicalData.diag_inv hh

theorem lapse_zero (x : X) : Einstein.NormalFlow.lapse G (point 0 x) = 1 := by
  simp [Einstein.NormalFlow.lapse,P.initial_inverse x]

theorem V_zero (x : X) : Einstein.NormalFlow.V G (point 0 x) = axis 0 := by
  ext i
  cases i using Fin.cases <;>
    simp [Einstein.NormalFlow.V_entry,P.initial_inverse x,axis]

theorem Y_velocity_zero (x : X) : deriv (fun s => P.Y (s,x)) 0 = 0 := by
  rw [(P.Y_derivative P.flow_setting.zero x).deriv,P.Y_zero]
  change spacePart (Einstein.NormalFlow.V G (point 0 x)) = 0
  rw [P.V_zero]
  ext i
  simp [spacePart,axis]

theorem h_zero (x : X) (i j : Fin 3) : Forms.h G (point 0 x) (axis i) (axis j) = h x i j := by
  rw [Forms.h_apply,Einstein.CanonicalData.sliceIn_apply,Einstein.CanonicalData.sliceIn_apply,
    Einstein.CanonicalSlab.metric_pair,P.induced]
  change Pi.single i 1 ⬝ᵥ h x *ᵥ Pi.single j 1 = _
  rw [Matrix.mulVec_single_one,single_dotProduct,one_mul]
  rfl

theorem normalD_zero (x : X) (i : Fin 3) :
    Forms.normalD G (point 0 x) (axis i) =
      WithLp.toLp 2 (Einstein.CanonicalData.derivativeNormal (openSlab (2*T)) G x i) := by
  let z := point 0 x
  have hz := P.zero_mem x
  have ht := ((P.form_setting.normal_smooth.contDiffAt
    ((isOpen_openSlab _).mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  ext μ
  let π₀ := EuclideanSpace.proj (𝕜 := ℝ) μ
  have hh := DFunLike.congr_fun (π₀.hasFDerivAt.comp x
    (ht.comp x sliceIn.hasFDerivAt)).fderiv (axis i)
  have he : fderiv ℝ (fun y => Einstein.CanonicalData.normal (G (point 0 y)) μ) x (axis i) =
      fderiv ℝ (Einstein.NormalFlow.normal G) z (sliceIn (axis i)) μ := by
    have H : (fun y => Einstein.CanonicalData.normal (G (point 0 y)) μ) =
        π₀ ∘ (Einstein.NormalFlow.normal G ∘ sliceIn) := by
      funext y
      rw [Function.comp_apply,Function.comp_apply,Einstein.NormalFlow.normal_canonical]
      rfl
    rw [H]
    exact hh
  change fderiv ℝ (Einstein.NormalFlow.normal G) z (sliceIn (axis i)) μ +
    Chart.christoffel (metric G) z (sliceIn (axis i)) (Einstein.NormalFlow.normal G z) μ =
      Einstein.CanonicalData.derivativeNormal (openSlab (2*T)) G x i μ
  rw [Einstein.CanonicalData.derivativeNormal,he]
  apply congrArg (_ + ·)
  rw [Einstein.CanonicalData.sliceIn_axis,Einstein.jetWithin_eq
    ((isOpen_openSlab _).interior_eq.symm ▸ hz)]
  conv_lhs => rw [← Sobolev.sum_coord_axis (Einstein.NormalFlow.normal G z),map_sum]
  change π₀ (∑ ν, Chart.christoffel (metric G) z (axis i.succ)
    (Einstein.NormalFlow.normal G z ν • axis ν)) = _
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,Einstein.NormalFlow.normal_canonical,WithLp.ofLp_toLp]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Einstein.christoffel_eq (isOpen_openSlab _) P.smooth P.form_setting.regular hz,mul_comm]
  rfl

theorem k_zero (x : X) (i j : Fin 3) : Forms.k G (point 0 x) (axis i) (axis j) = k x i j := by
  change -metric G (point 0 x) (Forms.normalD G (point 0 x) (axis i)) (sliceIn (axis j)) = _
  rw [P.normalD_zero,Einstein.CanonicalData.sliceIn_axis,Einstein.CanonicalSlab.metric_pair]
  exact congrArg (fun l : Field => l x i j) P.second

end Patch
end Curvature.WaveAtlas
