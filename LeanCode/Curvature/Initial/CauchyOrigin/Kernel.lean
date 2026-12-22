import Curvature.Initial.CauchyOrigin.Formula
import Curvature.Initial.Cap.Outer.Calculus

/-!
# Uniform kernel bounds at every spatial order

Extend the angular coordinate radially off the sphere. The radius
of the Fourier variable is an independent parameter, so these
bounds also hold at radius zero. The quantitative second-order
coefficient estimate retains the original ball radius.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CauchyOrigin
open Angular (Sphere Space)
open CauchyRows (X X₂ scale rep annular annular₂)
open FIO.Spectral (Energy)
open Inversion (Inputs Seed Sign Amplitude)
open Parabolic.Graph (Field)
open Optical.NormalData (plus minus)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Cap.Outer (smooth_lift lift)
open Coercivity (radial radial_unit)

theorem power_bound {R : ℝ} (hR : 0 < R) (u : X₂)
    (hf : Bounded R (CauchyRows.value u)) (i : Fin 2) :
    ‖CauchyRows.square (CauchyRows.power u) i‖ ≤ R * ‖scale (CauchyRows.value u) i‖ := by
  let f := CauchyRows.value u
  have he : ∀ᵐ ξ ∂volume,
      ‖CauchyRows.square (CauchyRows.power u) i ξ‖ ≤ R * ‖scale f i ξ‖ := by
    filter_upwards [hf i,FIO.radius_ae (CauchyRows.first u) i,CauchyRows.rep_recover f i]
      with ξ hx he hg
    rw [CauchyRows.first_radius,CauchyRows.first_value] at he
    rw [he,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
    by_cases hz : R < ‖ξ‖
    · change scale (CauchyRows.value u) i ξ = _ at hg
      rw [hg,hx hz,smul_zero,norm_zero,mul_zero]
      exact mul_nonneg hR.le le_rfl
    exact mul_le_mul_of_nonneg_right (le_of_not_gt hz) (norm_nonneg _)
  have ht := eLpNorm_le_mul_eLpNorm_of_ae_le_mul he 2
  rw [← Lp.enorm_def,← Lp.enorm_def,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hR.le] at ht
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hR.le (norm_nonneg _))).mp ht

abbrev Domain := Space × ℝ × Space
def openSet : Set Domain := {z | z.2.2 ≠ 0}
def kernel (v : Seed) (b : Amplitude) (a : ℝ → ℂ) (z : Domain) :=
  Complex.exp (Complex.I * (z.2.1:ℂ) * (v (z.1,radial z.2.2) : ℂ)) *
    b (z.1,radial z.2.2) * a z.2.1

def jets (F : Domain → ℂ) (j : ℕ) (z : Domain) :=
  iteratedFDeriv ℝ j (fun x => F (x,z.2)) z.1

theorem opened : IsOpen openSet := isOpen_ne_fun continuous_snd.snd continuous_const

theorem jets_smooth {F : Domain → ℂ} (hF : ContDiffOn ℝ ∞ F openSet) (j : ℕ) :
    ContDiffOn ℝ ∞ (jets F j) openSet := by
  induction j with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ Space ℂ).symm.contDiff.comp_contDiffOn hF
  | succ j ih =>
    let L := ContinuousLinearMap.inl ℝ Space (ℝ × Space)
    have hd := (ih.fderiv_of_isOpen opened (m := ∞) (by simp)).clm_comp (contDiffOn_const (c := L))
    let T := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => Space) ℂ).symm
    refine (T.contDiff.comp_contDiffOn hd).congr fun z hz => ?_
    have he := ((ih.contDiffAt (opened.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hv := (he.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv
    exact congrArg T hv

local notation "A" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)
variable {v : Seed} {b : Amplitude} {a : ℝ → ℂ}
    (hv : ContMDiff A 𝓘(ℝ,ℝ) ∞ v) (hb : ContMDiff A 𝓘(ℝ,ℂ) ∞ b) (ha : ContDiff ℝ ∞ a)
include hv hb ha

theorem kernel_smooth : ContDiffOn ℝ ∞ (kernel v b a) openSet := by
  let L : Domain → Space × Space := fun z => (z.1,z.2.2)
  have hl : ContDiff ℝ ∞ L := contDiff_fst.prodMk contDiff_snd.snd
  have hm : MapsTo L openSet Cap.Outer.Ω := fun _ h => h
  have hp := Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((smooth_lift hv).comp hl.contDiffOn hm)
  have hr : ContDiff ℝ ∞ (fun z : Domain => (z.2.1:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd.fst
  exact ((((contDiffOn_const.mul hr.contDiffOn).mul hp).cexp).mul
    ((smooth_lift hb).comp hl.contDiffOn hm)).mul (ha.comp contDiff_snd.fst).contDiffOn

theorem kernel_bounds {K : Set Space} (hK : IsCompact K) (R : ℝ) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ n, ∀ x ∈ K, ∀ r ∈ Icc 0 R, ∀ w : Sphere,
      ‖iteratedFDeriv ℝ j (fun y =>
        Complex.exp (Complex.I * (r:ℂ) * (v (y,w) : ℂ)) * b (y,w) * a r) x‖ ≤ B := by
  let L := K ×ˢ (Icc 0 R ×ˢ sphere (0:Space) 1)
  have hk : IsCompact L := hK.prod (isCompact_Icc.prod (isCompact_sphere _ _))
  have hs : L ⊆ openSet := fun z hz => (norm_eq_zero.not.mp
    (by rw [mem_sphere_zero_iff_norm.mp hz.2.2]; norm_num))
  let M := fun z => ∑ j ∈ Finset.range (n+1), ‖jets (kernel v b a) j z‖
  have hm : ContinuousOn M L := continuousOn_finsetSum _ fun j _ =>
    ((jets_smooth (kernel_smooth hv hb ha) j).continuousOn.mono hs).norm
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hm
  refine ⟨max B 0,le_max_right ..,?_⟩
  intro j hj x hx r hr w
  have hi := hB (x,r,w.val) ⟨hx,hr,w.property⟩
  rw [Real.norm_of_nonneg (show 0 ≤ M _ from Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hi
  have ht := (Finset.single_le_sum (f := fun m => ‖jets (kernel v b a) m (x,r,w.val)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans hi
  simpa only [jets,kernel,radial_unit] using ht.trans (le_max_left B 0)

end Curvature.Initial.CauchyOrigin
