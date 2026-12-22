import Curvature.Initial.SelectedSeed
import Curvature.FIO.SelectedChart.Cutoff
import Curvature.FIO.Coercivity.Inputs

/-!
# The two branches for zero data

For the flat case of `st:active-inverse:selected:main`, keep the
given upper frequency cutoff. The mixed deviation and both
amplitude defects vanish identically, and the uncut operator
is the unitary inverse Fourier transform on every bounded band.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SelectedFlat
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open Inversion (Seed Sign p q c)
open FIO
open FIO.Coercivity (AnnularBound Hypotheses)
open Optical.NormalData (column column_apply)
open Differentiate (unit)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

def metric : Field := fun _ => 1

theorem deviation (σ : Sign) :
    Branch.deviation (p Inversion.flat σ) = fun _ _ => 0 := by
  funext x ξ
  rw [Branch.deviation,PhysicalSeed.flat_signed,Branch.homogeneous]
  by_cases hx : ξ = 0
  · simp [hx]
  rw [Inversion.flat,Differentiate.unit_apply hx,real_inner_smul_right,
    mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hx),sub_self]

theorem profile : Branch.profileNorm (p Inversion.flat) = 0 := by
  have he : {a : ℝ | ∃ (σ : Sign) (x ξ : Space), ξ ≠ 0 ∧
      a = ‖Branch.mixed (Branch.deviation (p Inversion.flat σ)) x ξ‖} = {0} := by
    ext a
    constructor
    · rintro ⟨σ,x,ξ,_,rfl⟩
      simp [deviation,Branch.mixed,ContinuousLinearMap.opNorm_zero]
    intro ha
    obtain rfl : a = 0 := ha
    refine ⟨Optical.NormalData.plus,0,Sobolev.axis 0,?_,?_⟩
    · exact norm_pos_iff.mp (by rw [Sobolev.norm_axis]; exact one_pos)
    simp [deviation,Branch.mixed,ContinuousLinearMap.opNorm_zero]
  rw [Branch.profileNorm,he,csSup_singleton]

def branch (χ : SelectedChart.Cutoff) : Branch.Data where
  K := closedBall 0 (3/2)
  compact := isCompact_closedBall _ _
  p := p Inversion.flat
  smooth σ := by rw [PhysicalSeed.flat_signed]; exact Inversion.flat_smooth_phase
  exterior σ x _ w := by rw [PhysicalSeed.flat_signed]; rfl
  ρ := χ.ρ
  smooth_ρ := χ.smooth
  radial := χ.radial
  range_ρ := χ.range
  low := χ.low
  high := χ.high
  small := by rw [profile,mul_zero]; norm_num

theorem regularized (χ : SelectedChart.Cutoff) (σ : Sign) (f : Bounds.D) :
    (branch χ).regularized σ ⊤ f = FIO.frequency.symm f.val := by
  apply Lp.ext
  have hh := (branch χ).regularized_ae σ ⊤ f
  rw [Branch.Data.M_uncut,show (branch χ).p σ = Inversion.flat from
    PhysicalSeed.flat_signed σ] at hh
  exact hh.trans (Bounds.flat f).symm

theorem q_eq (σ : Sign) (x : Space) (w : Sphere) :
    q Inversion.flat σ (x,w) = w.val := by
  apply ext_inner_right ℝ
  intro v
  have he : (fun y => Inversion.flat (y,w)) = ⇑(innerSL ℝ w.val) :=
    funext fun _ => real_inner_comm _ _
  rw [q,column_apply,Optical.Dx,PhysicalSeed.flat_signed,he,(innerSL ℝ w.val).fderiv]
  rfl

theorem c_eq (σ : Sign) (x : Space) (w : Sphere) :
    c metric Inversion.flat σ (x,w) = 1 := by
  rw [c,Inversion.square,q_eq,Inversion.G,metric,inv_one,Parabolic.Graph.form_one,
    real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,Real.sqrt_one]

theorem annular {t : ℝ} (ht : 0 ≤ t) (v : Seed) : AnnularBound v (fun _ => 0) t := by
  intro f
  refine ⟨0,?_,?_,?_⟩
  · rw [map_zero]
    have hh : Differentiate.T v (fun _ => 0) f.val = 0 := by
      funext x
      simp [Differentiate.T,Differentiate.integrand]
    rw [hh]
    exact Lp.coeFn_zero _ _ _
  · rw [map_zero,norm_zero]
    exact mul_nonneg ht (norm_nonneg _)
  · rw [map_zero]
    rw [Sobolev.Homogeneous.DotH1.norm_gradient,norm_zero]
    exact mul_nonneg ht (norm_nonneg _)

theorem flat (χ : SelectedChart.Cutoff)
    (D : Inversion.Data (fun _ => 1) (fun _ => 1) Inversion.flat (3/2)) :
    ∃ d : Branch.Data, Hypotheses D d 0 := by
  refine ⟨branch χ,fun _ => rfl,rfl,?_,?_,le_rfl,by norm_num,?_,?_⟩
  · change (1 + Branch.cutoffNorm χ.ρ) * Branch.profileNorm (p Inversion.flat) ≤ _
    rw [profile,mul_zero]
    positivity
  · intro σ f
    rw [regularized,FIO.frequency.symm.norm_map]
    constructor <;> linarith only [sq_nonneg ‖f.val‖]
  · intro σ j
    have hh : FIO.Coercivity.spatial Inversion.flat σ j = fun _ => 0 := by
      funext z
      rcases z with ⟨x,w⟩
      simp [FIO.Coercivity.spatial,q_eq]
    rw [hh]
    exact annular le_rfl _
  intro σ
  have hh : FIO.Coercivity.velocity metric Inversion.flat σ = fun _ => 0 := by
    funext z
    rcases z with ⟨x,w⟩
    simp [FIO.Coercivity.velocity,c_eq]
  change AnnularBound _ (FIO.Coercivity.velocity metric Inversion.flat σ) _
  rw [hh]
  exact annular (by norm_num) _

theorem delta : Inversion.δ metric metric = 0 := by
  have hh : Inversion.defect metric = fun _ => 0 := by funext x; simp [Inversion.defect,metric]
  have hi : Inversion.G metric = metric := by funext x; simp [Inversion.G,metric]
  rw [Inversion.δ,hi,hh,Inversion.N]
  have hg : Sobolev.classicalGradient (fun _ : Space => (0:ℝ)) = 0 := by
    funext x
    apply PiLp.ext
    intro i
    simp [Sobolev.classicalGradient]
  simp [Inversion.n₀,Inversion.n₁,hg]
  exact .rfl

theorem eta : Inversion.η metric = 0 := by
  simp [Inversion.η,Inversion.n₀,Inversion.defect,Inversion.G,metric]
  exact .rfl

theorem metric_bounds :
    Inversion.η (fun _ => 1) ≤ 1/2 ∧
    9 * ENNReal.ofReal Sobolev.S₃ * Inversion.δ (fun _ => 1) (fun _ => 1) ≤ 1/4 := by
  change Inversion.η metric ≤ 1/2 ∧ 9 * ENNReal.ofReal Sobolev.S₃ * Inversion.δ metric metric ≤ 1/4
  rw [delta,eta,mul_zero]
  exact ⟨zero_le,zero_le⟩

end Curvature.Initial.SelectedFlat
