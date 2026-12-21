import Curvature.Geometry.NormalProduct.Orbit
import Curvature.Measure.Coarea.Background.Interval

/-!
# The clock coordinate is the orbit parameter

For `st:main:normal-product`, the level condition follows from the
normal velocity and the initial value alone. Constancy is tested on
each compact segment inside the orbit's parameter domain.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ}
    {D D' : Set ℝ} {γ η : ℝ → M} {s : ℝ} {p q : M}

namespace Orbit

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]

local notation "R" => 𝓘(ℝ,ℝ)

theorem of_velocity_at (hg : SmoothMetric I g) (ht : ContMDiff I R 1 t)
    (hn : ∀ p, clockSquare I g t p < 0) (hc : D.OrdConnected) (hp : s ∈ D) (he : t (γ s) = s)
    (hγ : ContMDiffOn R I 1 γ D)
    (hv : ∀ s ∈ D, mfderivWithin R I γ D s (1:ℝ) = normalVelocity I g t (γ s)) :
    Orbit I g t D γ := by
  refine ⟨hγ,?_,hv⟩
  let f := fun u => t (γ u) - u
  have hf : ContinuousOn f D :=
    (ht.continuous.comp_continuousOn hγ.continuousOn).sub continuousOn_id
  have hd (u) (hu : D ∈ 𝓝 u) : HasDerivAt f 0 u := by
    have hgr := (hγ.contMDiffAt hu).mdifferentiableAt one_ne_zero
    have htu := (ht (γ u)).mdifferentiableAt one_ne_zero
    have H := mfderiv_comp u htu hgr
    rw [mfderiv_eq_fderiv] at H
    have h₁ : HasDerivAt (t ∘ γ) 1 u := by
      have hh := (mdifferentiableAt_iff_differentiableAt.mp (htu.comp u hgr)).hasFDerivAt.hasDerivAt
      have hvel := hv _ (mem_of_mem_nhds hu)
      rw [mfderivWithin_of_mem_nhds hu] at hvel
      have hv' : fderiv ℝ (t ∘ γ) u (1:ℝ) = 1 := by
        rw [H]
        change mvfderiv I t (γ u) (mfderiv R I γ u (1:ℝ)) = 1
        rw [hvel]
        exact hg.normalVelocity_clock (hn _)
      rwa [hv'] at hh
    simpa only [sub_self] using! h₁.sub (hasDerivAt_id' u)
  have heq {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hab : a ≤ b) : f b = f a := by
    have hh := hc.out ha hb
    exact Coarea.constant_of_zero_derivative (hf.mono hh)
      (fun x hx => hd x (mem_of_superset (Icc_mem_nhds hx.1 hx.2) hh)) _ (right_mem_Icc.mpr hab)
  intro r hr
  have hr' : f r = f s := by
    rcases le_total s r with hle|hle
    · exact heq hp hr hle
    · exact (heq hr hp hle).symm
  exact sub_eq_zero.mp (hr'.trans (by simp [f,he]))

theorem of_velocity [∀ r : J, ChartedSpace X (Leaf J t r)] (h : Space I g J t)
    (hc : D.OrdConnected) (hp : t p ∈ D) (he : γ (t p) = p)
    (hγ : ContMDiffOn R I 1 γ D)
    (hv : ∀ s ∈ D, mfderivWithin R I γ D s (1:ℝ) = normalVelocity I g t (γ s)) :
    Orbit I g t D γ :=
  of_velocity_at h.slab.metric.toSmoothMetric h.slab.clock h.slab.timelike hc hp
    (congrArg t he) hγ hv

end Orbit
end Curvature.Temporal
