import Curvature.Harmonic.Transition.Maps
import Curvature.Harmonic.Transition.Identities

/-!
# Scalar differences of transition maps

Steps 1–2 of `st:fd019-2:atlas`. Subtract the equations after keeping
the varying principal coefficient on the left. The right side contains
only second derivatives of the smooth limit map and the difference
between inverse matrices.
-/

open Filter Metric Set Manifold
open scoped ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Transition

open FixedChart (MetricField)
open RicciCoordinates (part)

section Scalar

variable {U : Set X} {x : X}

private theorem component_smooth {f : X → X} (hf : ContDiffOn ℝ ∞ f U) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun y => f y i) U :=
  (EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.comp_contDiffOn hf

private theorem component_bound {f : X → X} (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    ‖fderiv ℝ (fun y => f y i) x‖ ≤ ‖fderiv ℝ f x‖ := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj i
  change ‖fderiv ℝ (L ∘ f) x‖ ≤ _
  rw [(L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
    (PiLp.norm_apply_le (fderiv ℝ f x v) i).trans ((fderiv ℝ f x).le_opNorm v)

private theorem partial_sub {f g : Scalar} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hx : x ∈ U) (i j : Fin 3) :
    part i (part j (f-g)) x = part i (part j f) x - part i (part j g) x := by
  have hn := ho.mem_nhds hx
  have he : part j (f-g) =ᶠ[𝓝 x] part j f - part j g := by
    filter_upwards [hn] with y hy
    rw [part, fderiv_sub ((hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
      ((hg.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))]
    rfl
  rw [part, he.fderiv_eq, fderiv_sub ((smooth_part ho hf j).contDiffAt hn |>.differentiableAt
    (by simp)) ((smooth_part ho hg j).contDiffAt hn |>.differentiableAt (by simp))]
  rfl

theorem difference_equation {f g : Scalar} {A B : MetricField} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hx : x ∈ U)
    (hA : principal A f x = 0) (hB : principal B g x = 0) :
    principal A (f-g) x = principal (B-A) g x := by
  unfold principal at hA hB ⊢
  simp only [partial_sub ho hf hg hx,Pi.sub_apply,Matrix.sub_apply,mul_sub,sub_mul,
    Finset.sum_sub_distrib,hA,hB]

end Scalar

universe u v
local notation "I" => 𝓘(ℝ, X)

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v}

def difference (S : Samples hg p r₀ ε A) (χ : A → OpenPartialHomeomorph X X)
    (a b : A) (i : Fin 3) (n : ℕ) (x : X) : ℝ :=
  pre S a b n x i - T χ a b x i

namespace Charts

variable [∀ j, ConnectedSpace (M j)] {S : Samples hg p r₀ ε A}
    {R : Realization S X} {χ : A → OpenPartialHomeomorph X X} {G : A → MetricField}
    (h : Charts R χ G)
include h

theorem limit_component (a b : A) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => T χ a b x i) (D χ a b) :=
  component_smooth (h.limit a b).2.1 i

variable [∀ j, T2Space (M j)]

theorem difference_uniform (a b : A) (i : Fin 3) :
    TendstoUniformlyOn (difference S χ a b i) 0 atTop (D χ a b) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.uniform a b) δ hδ] with n hn
  intro x hx
  have hd := hn x hx
  rw [dist_comm,dist_eq_norm] at hd
  rw [Pi.zero_apply,dist_zero_left]
  exact (PiLp.norm_apply_le (pre S a b n x - T χ a b x) i).trans_lt hd

theorem difference_eventually (a b : A) (i : Fin 3) :
    ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (difference S χ a b i n) (D χ a b) ∧
      (∀ x ∈ D χ a b, ‖fderiv ℝ (difference S χ a b i n) x‖ ≤ 2 * Real.exp ε) ∧
      EqOn (principal (fun x => (matrix S a b n x)⁻¹) (difference S χ a b i n))
        (principal ((fun x => (G a x)⁻¹) - (fun x => (matrix S a b n x)⁻¹))
          (fun y => T χ a b y i)) (D χ a b) := by
  have ho : IsOpen (D χ a b) := (T χ a b).open_source
  obtain ⟨_,hs,hb,he⟩ := h.limit a b
  filter_upwards [h.eventually a b] with n hn
  obtain ⟨_,_,hs',hb',he'⟩ := hn
  have h₁ := component_smooth hs' i
  have h₂ := component_smooth hs i
  refine ⟨h₁.sub h₂,fun x hx => ?_,fun x hx => ?_⟩
  · have hD₁ := (hs'.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
    have hD₂ := (hs.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
    apply (component_bound (hD₁.sub hD₂) i).trans
    rw [fderiv_sub hD₁ hD₂,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb' x hx) (hb x hx))
  · exact difference_equation ho h₁ h₂ hx (he' x hx i) (he x hx i)

end Charts
end Curvature.Harmonic.Transition
