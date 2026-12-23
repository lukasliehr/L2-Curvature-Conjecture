import Curvature.ProductSlab.Completed.Strips

/-!
# The conditions of a cut on smaller windows

For `st:fd160-1:restrict-chart`. The leaf, section and Sobolev conditions concern single leaves,
hence they hold on every smaller window. The coefficient lengths are the ones of the larger window
at the same points, and restriction decreases every norm in time.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Atoms (connection)
open Connection (matrix lower upperSquares)
open Optical.NormalizedPhase.Interval
open Optical.ReferenceCut

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {V W : Window S} (h : V.J.carrier ⊆ W.J.carrier) {lam K b : ℝ}

namespace Framed

variable {D : Framed S}

include h in
theorem Cut.restrict (hc : D.Cut W lam K) : D.Cut V lam K where
  one_le_lam := hc.one_le_lam
  one_le := hc.one_le
  lapse q := by
    rw [D.n_cut h q]
    exact hc.lapse (cut h q)
  metric r x v := hc.metric (V.J.inclusion h r) x v

include h in
theorem Sobolev.restrict (hs : D.Sobolev W K) : D.Sobolev V K where
  scalar r := hs.scalar (V.J.inclusion h r)
  covector r := hs.covector (V.J.inclusion h r)

variable (D)

theorem connection_cut (μ : Fin 4) (q : V.J × Space) :
    connection (D.setting V) μ q = connection (D.setting W) μ (cut h q) :=
  congrArg lower (D.A_cut h μ q)

theorem matrix_cut (μ ν : Fin 4) (q : V.J × Space) :
    matrix (Connection.D A ((D.setting V).e μ)) (connection (D.setting V) ν) q =
      matrix (Connection.D A ((D.setting W).e μ)) (connection (D.setting W) ν) (cut h q) := by
  ext i j
  have he : (fun z => connection (D.setting V) ν z i j) =
      (fun z => connection (D.setting W) ν z i j) ∘ cut h :=
    funext fun z => congrArg (fun B => B i j) (D.connection_cut h ν z)
  change Connection.D A ((D.setting V).e μ) (fun z => connection (D.setting V) ν z i j) q = _
  rw [he]
  exact D.D_cut h (smooth_connection (D.setting W) ν i j).mdifferentiable q μ

theorem spatialLen_cut : spatialLen (D.setting V) = spatialLen (D.setting W) ∘ cut h :=
  funext fun q => congrArg Real.sqrt (Finset.sum_congr rfl fun i _ =>
    congrArg upperSquares (D.connection_cut h i.succ q))

theorem temporalLen_cut : temporalLen (D.setting V) = temporalLen (D.setting W) ∘ cut h :=
  funext fun q => congrArg (fun B => √(upperSquares B)) (D.connection_cut h 0 q)

theorem spatialGradLen_cut :
    spatialGradLen (D.setting V) = spatialGradLen (D.setting W) ∘ cut h :=
  funext fun q => congrArg Real.sqrt (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl
    fun i _ => congrArg upperSquares (D.matrix_cut h i.succ j.succ q))

theorem temporalGradLen_cut :
    temporalGradLen (D.setting V) = temporalGradLen (D.setting W) ∘ cut h :=
  funext fun q => congrArg Real.sqrt (Finset.sum_congr rfl
    fun i _ => congrArg upperSquares (D.matrix_cut h i.succ 0 q))

theorem temporalTimeLen_cut :
    temporalTimeLen (D.setting V) = temporalTimeLen (D.setting W) ∘ cut h :=
  funext fun q => congrArg (fun B => √(upperSquares B)) (D.matrix_cut h 0 0 q)

theorem lapseLen_cut : lapseLen (D.setting V) = lapseLen (D.setting W) ∘ cut h :=
  funext fun q => congrArg Real.sqrt (Finset.sum_congr rfl
    fun i _ => congrArg (· ^ 2) (D.a_cut h i q))

theorem velocityLen_cut : gradLen (D.setting V) ((D.setting V).T (D.n V)) =
    gradLen (D.setting W) ((D.setting W).T (D.n W)) ∘ cut h := by
  have hn : D.n V = D.n W ∘ cut h := funext (D.n_cut h)
  have hT : (D.setting V).T (D.n V) = (D.setting W).T (D.n W) ∘ cut h := by
    rw [hn]
    exact funext fun q => D.T_cut h (D.n_smooth W).mdifferentiable q
  rw [hT]
  exact funext fun q => congrArg (fun v => √(Atoms.arraySq v))
    (D.d_cut h (smooth_T _ (D.n_smooth W)).mdifferentiable q)

include h in
/-- Restriction decreases the coefficient norm. -/
theorem coefficientSize_cut : D.coefficientSize V ≤ D.coefficientSize W := by
  rw [coefficientSize,coefficientSize,D.spatialLen_cut h,D.temporalLen_cut h,
    D.spatialGradLen_cut h,D.temporalGradLen_cut h,D.temporalTimeLen_cut h,D.lapseLen_cut h,
    D.velocityLen_cut h]
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_)
    ?_) ?_) ?_) ?_) ?_) ?_
  · exact timeNorm_cut_le h ⊤ fun r => D.norm W 2 (spatialLen (D.setting W)) r +
      D.norm W 3 (spatialLen (D.setting W)) r + D.norm W 6 (spatialLen (D.setting W)) r
  · exact D.mixed_cut_le h _ _ _
  · exact timeNorm_cut_le h ⊤ fun r => D.norm W 4 (temporalLen (D.setting W)) r +
      D.norm W 6 (temporalLen (D.setting W)) r
  · exact D.mixed_cut_le h _ _ _
  · exact D.mixed_cut_le h _ _ _
  · exact D.mixed_cut_le h _ _ _
  · exact timeNorm_cut_le h ⊤ fun r => D.norm W 3 (lapseLen (D.setting W)) r +
      D.norm W ⊤ (lapseLen (D.setting W)) r
  · exact D.mixed_cut_le h _ _ _

variable {D}

include h in
theorem Coefficients.restrict (hB : D.Coefficients W b) : D.Coefficients V b :=
  ⟨hB.nonneg,(D.coefficientSize_cut h).trans hB.bound⟩

end Framed

namespace Data

variable (D : Data S) (σ : Sign) (θ : Sphere)

theorem area_section (W : Window S) (c : ℝ) (t : W.J) :
    D.area W σ θ c t = ((D.null W σ θ).sectionMeasure t.val c).map Prod.snd := by
  rw [(D.null W σ θ).sectionMeasure_eq,Measure.map_map measurable_snd
    ((D.null W σ θ).section_embedding t c).continuous.measurable]
  rfl

/-- The sections of a label and their areas do not depend on the window. -/
theorem area_cut (c : ℝ) (t : V.J) :
    D.area V σ θ c t = D.area W σ θ c (V.J.inclusion h t) := by
  have H : ∀ (G : BilinearField A (V.J × Space)) (n' : Coarea.NullSetting (V := Space) A G V.J
      (Optical.NormalizedPhase.Product.cutClock V.J) (fun _ => Space) slice (D.w V σ θ)),
      G = inducedField A A (cut h) (D.metric W) →
      (n'.sectionMeasure t.val c).map (cut h) = (D.null W σ θ).sectionMeasure t.val c := by
    rintro _ n' rfl
    exact (cut_etale h).section_measure (D.null W σ θ) n' (cut_embedding h) h
      (fun _ => cut_mem_range h) t c
  have he := H _ (D.null V σ θ) (D.metric_cut h)
  rw [D.area_section,D.area_section]
  refine Eq.trans ?_ (congrArg (Measure.map Prod.snd) he)
  rw [Measure.map_map measurable_snd (cut_embedding h).continuous.measurable]
  rfl

variable {D}

include h in
theorem Sections.restrict (hs : D.Sections W K) : D.Sections V K := by
  intro H r hr f hf h₆ h₂
  rw [D.area_cut h]
  exact hs (H.extend h) (V.J.inclusion h r) hr f hf h₆ h₂

include h in
/-- The labels over a smaller window have the same strips. -/
theorem StripBalance.restrict (hb : D.StripBalance W) : D.StripBalance V :=
  fun H => hb (H.extend h)

end Data
end Curvature.ProductSlab
