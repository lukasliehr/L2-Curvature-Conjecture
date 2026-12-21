import Curvature.Angular.Arc
import Curvature.Angular.CrossMap.Jacobian
import Curvature.Initial.Local.Rotations
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Ambient representatives for round derivatives

For Definition 59.1 (`st:initial-coercivity:setting`), use the same
radial extension at every point of the sphere. Smoothness is local:
to compose with a sphere map, first pass through a globally smooth
retraction to a ball avoiding the origin.
-/

open Filter Metric Set Manifold
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.Coercivity

open Angular (Sphere Space planeAt)
open Local.Rotation (Index patch project inverse project_smooth inverse_smooth left project_ball)

def radial (x : Space) : Sphere :=
  if h : x = 0 then ⟨Sobolev.axis (0 : Fin 3),by simp [Sobolev.norm_axis]⟩
  else ⟨‖x‖⁻¹ • x,by
    simp only [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)⟩

@[simp] theorem radial_unit (w : Sphere) : radial w.val = w := by
  apply Subtype.ext
  rw [radial,dif_neg (ne_zero_of_mem_unit_sphere w)]
  simp

private theorem local_nonzero (w : Sphere) :
    ∃ r : Space → Space, ContDiff ℝ ∞ r ∧ (∀ x, r x ≠ 0) ∧ r =ᶠ[𝓝 w.val] id := by
  obtain ⟨f,hf,_,hd,_,hx⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (ball_mem_nhds w.val (by norm_num : (0:ℝ) < 1))
  let a := fun x => Real.smoothTransition (2*f x)
  have hc : ContDiff ℝ ∞ a :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hd)
  refine ⟨fun x => w.val + a x • (x-w.val),
    contDiff_const.add (hc.smul (contDiff_id.sub contDiff_const)),?_,?_⟩
  · intro x
    have hh : w.val + a x • (x-w.val) ∈ ball w.val 1 := by
      by_cases h : f x = 0
      · simp [a,h]
      · exact (convex_ball w.val (1:ℝ)).add_smul_sub_mem
          (mem_ball_self zero_lt_one) (hf (subset_tsupport f h))
          ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    intro he
    change w.val + a x • (x-w.val) = 0 at he
    rw [he] at hh
    simp [mem_ball] at hh
  · have hh : (1:ℝ) < 2 * f w.val := by rw [hx]; norm_num
    filter_upwards [((continuous_const.mul hd.continuous).continuousAt).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hh)] with y hy
    dsimp only [a,id]
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 2*f y from le_of_lt hy),
      one_smul]
    abel

theorem radial_smooth (w : Sphere) :
    ContMDiffAt 𝓘(ℝ,Space) (𝓡 2) ∞ radial w.val := by
  obtain ⟨r,hr,hn,he⟩ := local_nonzero w
  have hc : ContDiff ℝ ∞ (fun x => ‖r x‖⁻¹ • r x) :=
    ((hr.norm ℝ hn).inv fun x => norm_ne_zero_iff.mpr (hn x)).smul hr
  have h : ContMDiff 𝓘(ℝ,Space) (𝓡 2) ∞ (radial ∘ r) := by
    have ht : ContDiff ℝ ∞ (fun x => (radial (r x)).val) := by
      simpa only [radial,dif_neg (hn _)] using! hc
    exact ht.contMDiff.codRestrict_sphere (n := 2) (fun x => (radial (r x)).property)
  refine (h w.val).congr_of_eventuallyEq ?_
  filter_upwards [he] with x hx
  exact congrArg radial hx.symm

def ext (F : Sphere → ℝ) (x : Space) := F (radial x)

@[simp] theorem ext_unit (F : Sphere → ℝ) (w : Sphere) : ext F w.val = F w := by
  rw [ext,radial_unit]

theorem ext_smooth {F : Sphere → ℝ} {n : ℕ∞ω} (h : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) n F)
    (w : Sphere) (hn : n ≤ ∞) : ContDiffAt ℝ n (ext F) w.val :=
  ((h _).comp w.val ((radial_smooth w).of_le hn)).contDiffAt

theorem hemisphere_smooth {F : Sphere → ℝ} {n : ℕ∞ω} (hn : n ≤ ∞) :
    ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) n F ↔
      ∀ c : Index, ContDiffOn ℝ n (ext F ∘ inverse c) (ball 0 1) := by
  constructor
  · intro h c y hy
    obtain ⟨w,_,he⟩ := Local.Rotation.inverse_mem c hy
    have hv : ContDiffAt ℝ n (ext F) (inverse c y) := he ▸ ext_smooth h w hn
    exact hv.comp_contDiffWithinAt y ((inverse_smooth c).of_le hn y hy)
  intro h w
  obtain ⟨c,hc⟩ := Local.Rotation.cover (by norm_num : (0:ℝ) ≤ 1/2) w
  have hp := project_ball hc
  have hq : ContMDiff (𝓡 2) 𝓘(ℝ,Angular.ChartPlane) n
      (fun z : Sphere => project c z.val) :=
    ((project_smooth c).of_le hn).contMDiff.comp contMDiff_coe_sphere
  refine (((h c).contDiffAt (isOpen_ball.mem_nhds hp)).contMDiffAt.comp w
    (hq w)).congr_of_eventuallyEq ?_
  filter_upwards [(Local.Rotation.open_patch 0 c).mem_nhds hc] with z hz
  simp only [Function.comp_apply,left hz,ext_unit]

end Curvature.Initial.Coercivity
