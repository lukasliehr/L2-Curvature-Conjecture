import Curvature.Connection.Equations.Spatial
import Curvature.Connection.Temporal.NormalProduct
import Curvature.Coulomb.Restart.Hessian
import Curvature.Geometry.Temporal.Interior.Model
import Curvature.Harmonic.Change
import Curvature.Measure.CoordinateDensity.Cartesian
import Curvature.Weighted.GeometricOps.Basic

/-!
# Laplacian and fixed volume in the normal coordinates

Lemma `st:fd040-2:chart-operator`. The evolution identities are those of `ProductMetric`. The
trace of the leaf Hessian in the frame is the intrinsic Laplacian of the leaf metric, and in the
identity chart this is `ρ⁻¹ ∂_α(ρ G^{αβ} ∂_β z)` and `G^{αβ} ∂_α ∂_β z + b^β ∂_β z`. The volume of
a leaf has the density `ρ(s,·)`, which does not depend on `s`.
-/

open Filter Module MeasureTheory Set Manifold IsManifold Matrix
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Connection

open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

/-- The trace of the leaf Hessian in the frame is the Laplacian of the leaf metric. -/
theorem Setting.laplacian_harmonic (C : Setting I g t) {N : Type*} [TopologicalSpace N]
    [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N] {s : ℝ} {j : N → M} (L : Level I 𝓘(ℝ,X) t s j)
    {w : N → ℝ} (hw : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ w) (x : N) :
    C.laplacian L w x = Harmonic.laplacian (C.spatial L) w x := by
  let e : DivCurl.Frame (C.spatial L) x :=
    ⟨C.leafFrame L x,fun i k => C.leafFrame_orthonormal L x i k⟩
  rw [Green.LogLapse.frame_hessian (C.spatial L) hw e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Coulomb.hessian_block (C.spatial L) hw e,Coulomb.cov_differential (C.spatial L) hw,
    ← C.leafFrame_apply L x i]
  rfl

namespace Temporal

open Bel (ChartSmooth)
open Optical.NormalData (Event)
open RicciCoordinates (part)
open Sobolev (axis)

/-- The coordinate matrix in the identity chart. -/
theorem identity_matrix (h : BilinearField 𝓘(ℝ,X) X) :
    Harmonic.metricMatrix (OpenPartialHomeomorph.refl X) h = fun y => entriesL (h y) := by
  funext y
  ext i j
  have he := congrFun (_root_.Curvature.Temporal.Interior.coefficients_refl (E := X) fun y => h y) y
  exact DFunLike.congr_fun (DFunLike.congr_fun he (axis i)) (axis j)

namespace ProductChart

variable {C : Setting I g t} {Ω : Set Event} (P : ProductChart C Ω) {s : ℝ}
  (hs : ∀ x : X, (s,x) ∈ Ω)

/-- The coefficient `b^γ = -G^{αβ} Γ^γ_{αβ}` with the Christoffel symbols of the leaf metric. -/
def drift (z : Event) (γ : Fin 3) : ℝ :=
  -∑ α, ∑ β, P.inv z α β * RicciCoordinates.Γ (fun y => P.gram (z.1,y)) γ α β z.2

include hs in
theorem leaf_metric : Weighted.Geometric.Metric ⊤ fun y : X => P.gram (s,y) :=
  ⟨(leaf_smooth P.gram_smooth hs).contDiffOn,fun y _ => P.gram_posDef (hs y)⟩

/-- The two expressions of the leaf Laplacian. -/
theorem laplacian_chart {z : Event → ℝ} (hz : ChartSmooth Ω z) (x : X) :
    C.lap (z ∘ P.map) (P.slice hs x) =
      Harmonic.laplacian (P.leaf_riemannian hs) (fun y => z (s,y)) x ∧
    Harmonic.laplacian (P.leaf_riemannian hs) (fun y => z (s,y)) x =
      (∑ α, ∑ β, P.inv (s,x) α β * part α (part β fun y => z (s,y)) x) +
        ∑ β, P.drift (s,x) β * part β (fun y => z (s,y)) x ∧
    Harmonic.laplacian (P.leaf_riemannian hs) (fun y => z (s,y)) x =
      (P.ρ (s,x))⁻¹ * ∑ α, part α (fun y => ∑ β, P.ρ (s,y) * P.inv (s,y) α β *
        part β (fun y => z (s,y)) y) x := by
  have hw := leaf_smooth hz hs
  have hm : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ fun y => z (s,y) := contMDiff_iff_contDiff.mpr hw
  have hc : ((z ∘ P.map) ∘ P.slice hs) = fun y => z (s,y) := funext fun y => by
    rw [Function.comp_apply,Function.comp_apply,P.map_slice hs]
  have hl : Harmonic.laplacian (P.leaf_riemannian hs) (fun y => z (s,y)) x =
      RicciCoordinates.laplace (fun y => P.gram (s,y)) (fun y => z (s,y)) x := by
    have h := Harmonic.laplace_chart (P.leaf_riemannian hs)
      (χ := OpenPartialHomeomorph.refl X) (p := x)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,X)) (n := ∞) (0 : X)) (mem_univ x)
      isOpen_univ ((hm.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contMDiffOn)
      (mem_univ x)
    rw [identity_matrix] at h
    exact h.symm
  refine ⟨?_,?_,hl⟩
  · rw [C.lap_leaf (P.slice_level hs) (P.scalar hz),Setting.restrictedLaplacian,hc,
      C.laplacian_harmonic (P.slice_level hs) hm]
    have hh {h₁ h₂ : BilinearField 𝓘(ℝ,X) X} (he : h₁ = h₂) (r₁ : IsRiemannian 𝓘(ℝ,X) h₁)
        (r₂ : IsRiemannian 𝓘(ℝ,X) h₂) (w : X → ℝ) :
        Harmonic.laplacian r₁ w = Harmonic.laplacian r₂ w := by
      subst he
      rfl
    exact congrFun (hh (P.slice_metric hs) _ _ _) x
  · have h₁ := (P.leaf_metric hs).one
    rw [hl,h₁.laplace_formula (mem_univ x) (hw.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn,sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun γ _ => ?_)
    rw [← h₁.contraction (mem_univ x),drift,neg_mul]
    rfl

/-- The volume of a leaf. -/
theorem leaf_volume : Harmonic.volumeMeasure (P.leaf_riemannian hs) =
    volume.withDensity fun x => ENNReal.ofReal (P.ρ (s,x)) := by
  refine (CoordinateDensity.volume_eq (d := 3) (P.leaf_riemannian hs)).trans ?_
  refine congrArg _ (funext fun x => congrArg ENNReal.ofReal ?_)
  rw [CoordinateDensity.density,ρ]
  refine congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => √A.det) ?_
  ext i j
  exact CoordinateDensity.matrix_apply _ x i j

end ProductChart

namespace NormalProduct

variable {C : Setting I g t} {a b : ℝ} (N : NormalProduct C a b)

/-- The density is the same on all leaves. -/
theorem density_constant {r s : ℝ} (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) (x : X) :
    N.chart.ρ (r,x) = N.chart.ρ (s,x) := by
  rcases N.le.eq_or_lt with h | h
  · rw [show r = s from le_antisymm (hr.2.trans (h.ge.trans hs.1)) (hs.2.trans (h.ge.trans hr.1))]
  have hd (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt (fun r => N.chart.ρ (r,x)) 0 (Icc a b) u := by
    have h := time_has N.chart.ρ_smooth (T := Icc a b) (fun r hr => N.mem hr x) hu
    obtain ⟨p,hp⟩ := N.chart.exists_point (N.mem hu x)
    have h₀ := N.chart.ρ_time p
    rw [hp] at h₀
    rwa [show dot N.Ω N.chart.ρ (u,x) = 0 from h₀] at h
  refine (convex_Icc a b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun r => N.chart.ρ (r,x)) (fun u hu => (hd u hu).differentiableWithinAt)
    (fun u hu => ?_) hr hs
  rw [(hd u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc h u hu)]
  simp

/-- **Lemma `st:fd040-2:chart-operator`.** The evolution of `G^{αβ}` and `ρ`, the two expressions
of the leaf Laplacian and the volume of the leaves. -/
theorem chart_operator :
    (∀ p, ∀ α β, dot N.Ω (fun z => N.chart.inv z α β) (N.chart.map p) =
      2 * lapse I g t p * ∑ γ, ∑ η, N.chart.inv (N.chart.map p) α γ *
        N.chart.inv (N.chart.map p) β η * C.second p
          (N.chart.pull (fun _ => ((0:ℝ),axis γ)) p) (N.chart.pull (fun _ => ((0:ℝ),axis η)) p)) ∧
    (∀ p, dot N.Ω N.chart.ρ (N.chart.map p) = 0) ∧
    (∀ r ∈ Icc a b, ∀ s ∈ Icc a b, ∀ x, N.chart.ρ (r,x) = N.chart.ρ (s,x)) ∧
    (∀ s, ∀ hs : s ∈ Icc a b, ∀ z : Event → ℝ, ChartSmooth N.Ω z → ∀ x : X,
      let Δ := Harmonic.laplacian (N.chart.leaf_riemannian (N.mem hs)) fun y => z (s,y)
      C.lap (z ∘ N.chart.map) (N.chart.slice (N.mem hs) x) = Δ x ∧
      Δ x = (∑ α, ∑ β, N.chart.inv (s,x) α β * part α (part β fun y => z (s,y)) x) +
        ∑ β, N.chart.drift (s,x) β * part β (fun y => z (s,y)) x ∧
      Δ x = (N.chart.ρ (s,x))⁻¹ * ∑ α, part α (fun y => ∑ β, N.chart.ρ (s,y) *
        N.chart.inv (s,y) α β * part β (fun y => z (s,y)) y) x) ∧
    ∀ r, ∀ hr : r ∈ Icc a b, ∀ s ∈ Icc a b,
      Harmonic.volumeMeasure (N.chart.leaf_riemannian (N.mem hr)) =
        volume.withDensity fun x => ENNReal.ofReal (N.chart.ρ (s,x)) := by
  refine ⟨fun p α β => ?_,N.chart.ρ_time,fun r hr s hs x => N.density_constant hr hs x,
    fun s hs z hz x => N.chart.laplacian_chart (N.mem hs) hz x,fun r hr s hs => ?_⟩
  · have hm := N.chart.mem p
    have h := ((RicciCoordinates.coord α β).hasFDerivAt.comp_hasFDerivWithinAt _
      (N.chart.inv_smooth.has hm)).fderivWithin (N.chart.unique _ hm)
    refine (DFunLike.congr_fun h ((1:ℝ),(0:X))).trans ?_
    have he := congrArg (RicciCoordinates.coord α β) (N.chart.inv_time p)
    refine he.trans ?_
    rw [map_smul,N.chart.lapse_eq]
    rfl
  · rw [N.chart.leaf_volume (N.mem hr)]
    exact congrArg _ (funext fun x => congrArg ENNReal.ofReal (N.density_constant hr hs x))

end NormalProduct
end Temporal
end Curvature.Connection
