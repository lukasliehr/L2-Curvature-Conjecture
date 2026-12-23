import Curvature.Optical.NormalizedPhase.Manifold.Metric
import Curvature.Terminal.Collar.Local

/-!
# The metric `-n² dt² + γ_t` on the product of an interval with a three-manifold

Let `n` and `γ` be a positive function and positive definite forms on a three-manifold `N` which
depend on a time in an interval `K`, with local smooth extensions across the included ends in
every preferred chart of `N`. Then `-n² dt² + γ_t` is a smooth Lorentzian metric on the manifold
with boundary `K × N`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Showcase.Product

open Atlas (coefficients coefficients_apply differential)
open Chart (Form Lin)
open Harmonic (X)
open Optical (Slab.Germ Slab.side)
open Optical.ClosedData (productForm productForm_apply productForm_invertible productForm_smooth)
open Terminal.Collar (chart_apply chart_source LorentzAt lorentzian_of_points model_finrank)
open Terminal.ShiftedMetric (dv dv_invertible model out_chart val_smooth)
open Time (halfModel)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "S₃" => 𝓘(ℝ,X)

/-- A positive lapse `n` and positive definite forms `γ` on `N` for the times in `K`, which are
smooth up to the included ends in the preferred charts of `N`. -/
structure Fields (K : Time.Domain) (N : Type*) [TopologicalSpace N] [ChartedSpace X N] where
  n : ℝ → N → ℝ
  γ : ℝ → BilinearField S₃ N
  n_pos : ∀ s ∈ K.carrier, ∀ x, 0 < n s x
  symm : ∀ s ∈ K.carrier, ∀ x u v, γ s x u v = γ s x v u
  pos : ∀ s ∈ K.carrier, ∀ x u, u ≠ 0 → 0 < γ s x u u
  smooth_n : ∀ a : N, ∀ z ∈ K.carrier ×ˢ (chartAt X a).target,
    Slab.Germ K.carrier (fun w : ℝ × X => n w.1 ((chartAt X a).symm w.2)) z
  smooth_γ : ∀ a : N, ∀ z ∈ K.carrier ×ˢ (chartAt X a).target,
    Slab.Germ K.carrier (fun w : ℝ × X => coefficients (chartAt X a) (γ w.1) w.2) z

variable {K : Time.Domain} {N : Type*} [TopologicalSpace N] [ChartedSpace X N]

/-- A tangent vector of the product as a real time component and a vector of labels. -/
def split (z : K × N) : TangentSpace model z →L[ℝ] ℝ × X :=
  (dv z.1).prodMap (ContinuousLinearMap.id ℝ X)

theorem split_apply (z : K × N) (u : TangentSpace model z) : split z u = (dv z.1 u.1,u.2) := rfl

theorem split_invertible (z : K × N) : (split z).IsInvertible := by
  obtain ⟨L,hL⟩ := dv_invertible z.1
  refine ⟨L.prodCongr (ContinuousLinearEquiv.refl ℝ X),?_⟩
  rw [split,← hL]
  rfl

section Coordinates

/-- Real time and a label chart. -/
def coord (a z : K × N) : ℝ × X := (z.1.val,chartAt X a.2 z.2)

/-- Real time and a label chart as a function of a chart of the product. -/
def back (a : K × N) (y : ℝ × X) : ℝ × X := ((K.preferred a.1).out y.1,y.2)

omit [TopologicalSpace N] [ChartedSpace X N] in
theorem back_smooth (a : K × N) : ContDiff ℝ ∞ (back a) :=
  ((K.preferred a.1).out_smooth.comp contDiff_fst).prodMk contDiff_snd

variable {a z : K × N} (hz : z ∈ (extChartAt model a).source)
include hz

theorem label_mem : z.2 ∈ (chartAt X a.2).source := by
  simpa only [extChartAt_source] using ((chart_source a z).mp hz).2

theorem back_chart : back a (extChartAt model a z) = coord a z := by
  rw [chart_apply]
  exact Prod.ext (out_chart ((chart_source a z).mp hz).1) rfl

variable [IsManifold S₃ ∞ N]

omit hz in
theorem coord_deriv (hq : z.2 ∈ (chartAt X a.2).source) :
    HasMFDerivAt model 𝓘(ℝ,ℝ × X) (coord a) z
      (((dv z.1).comp (.fst ℝ (TangentSpace halfModel z.1) (TangentSpace S₃ z.2))).prod
        ((differential (chart_mem_maximalAtlas a.2) hq : TangentSpace S₃ z.2 →L[ℝ] X).comp
          (.snd ℝ (TangentSpace halfModel z.1) (TangentSpace S₃ z.2)))) := by
  have h₁ := ((val_smooth (J := K)).mdifferentiable (by simp) z.1).hasMFDerivAt
  have h₂ := ((contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := S₃) (n := ∞) a.2)
    hq).mdifferentiableAt (by simp)).hasMFDerivAt
  have h₁' := h₁.comp z (hasMFDerivAt_fst (I' := S₃) z)
  have h₂' := h₂.comp z (hasMFDerivAt_snd (I := halfModel) z)
  exact ⟨h₁'.1.prodMk h₂'.1,h₁'.2.prodMk h₂'.2⟩

/-- The differential of the passage from a chart of the product to real time and a label chart. -/
theorem back_deriv (u : TangentSpace model z) :
    fderiv ℝ (back a) (extChartAt model a z) (chartD model a z u) =
      (dv z.1 u.1,differential (chart_mem_maximalAtlas a.2) (label_mem hz) u.2) := by
  have hb : MDifferentiableAt 𝓘(ℝ,ℝ × X) 𝓘(ℝ,ℝ × X) (back a) (extChartAt model a z) :=
    ((back_smooth a).differentiable (by simp) _).mdifferentiableAt
  have hc : MDifferentiableAt model 𝓘(ℝ,ℝ × X) (extChartAt model a) z :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source model])
  have he : back a ∘ extChartAt model a =ᶠ[𝓝 z] coord a := by
    filter_upwards [(isOpen_extChartAt_source (I := model) a).mem_nhds hz] with w hw
    exact back_chart hw
  have h := he.mfderiv_eq (I := model) (I' := 𝓘(ℝ,ℝ × X))
  rw [mfderiv_comp z hb hc,mfderiv_eq_fderiv,(coord_deriv (label_mem hz)).mfderiv] at h
  exact DFunLike.congr_fun h u

end Coordinates

/-- An invertible pullback of a product form has a Lorentz frame. -/
private theorem pulled_frame {n : ℝ} {h : Form X} (hn : 0 < n) (hs : ∀ v w, h v w = h w v)
    (hp : ∀ v, v ≠ 0 → 0 < h v v) {L : ℝ × X →L[ℝ] ℝ × X} (hL : L.IsInvertible) :
    ∃ b : Basis (Fin (finrank ℝ (ℝ × X))) ℝ (ℝ × X), ∃ h₀ : 0 < finrank ℝ (ℝ × X),
      Observer.LorentzFrame (pullForm L (productForm n h)).toBilinForm b ⟨0,h₀⟩ := by
  obtain ⟨b,hb⟩ := Optical.NormalizedPhase.product_frame hn hs hp
  obtain ⟨e,rfl⟩ := hL
  have hd : 1+3 = finrank ℝ (ℝ × X) := model_finrank.symm
  refine ⟨(b.map e.symm.toLinearEquiv).reindex (finCongr hd),by rw [model_finrank]; norm_num,
    fun i j => ?_⟩
  rw [Basis.reindex_apply,Basis.reindex_apply,Basis.map_apply,Basis.map_apply]
  change productForm n h (e (e.symm (b _))) (e (e.symm (b _))) = _
  rw [e.apply_symm_apply,e.apply_symm_apply]
  refine (hb _ _).trans ?_
  simp only [finCongr_symm,finCongr_apply,Fin.ext_iff,Fin.val_cast]
  rfl

namespace Fields

variable (P : Fields K N)

/-- The form of the labels at a point of the product, on the model space. -/
def fibre (z : K × N) : Form X := P.γ z.1 z.2

/-- The metric `-n² dt² + γ_t` on the product manifold. -/
def metric : BilinearField model (K × N) := fun z =>
  pullForm (E := ℝ × X) (T := ℝ × X) (split z) (productForm (P.n z.1 z.2) (P.fibre z))

variable {P}

theorem fibre_symm (z : K × N) (u v : X) : P.fibre z u v = P.fibre z v u :=
  P.symm _ z.1.property z.2 u v

theorem fibre_pos (z : K × N) (u : X) (hu : u ≠ 0) : 0 < P.fibre z u u :=
  P.pos _ z.1.property z.2 u hu

theorem metric_split (z : K × N) (u v : TangentSpace model z) :
    P.metric z u v = productForm (P.n z.1 z.2) (P.fibre z) (split z u) (split z v) := rfl

theorem metric_apply (z : K × N) (u v : TangentSpace model z) :
    P.metric z u v = -(P.n z.1 z.2)^2 * dv z.1 u.1 * dv z.1 v.1 + P.γ z.1 z.2 u.2 v.2 :=
  (metric_split z u v).trans (productForm_apply _ _ _ _)

theorem metric_symm (z : K × N) (u v : TangentSpace model z) :
    P.metric z u v = P.metric z v u := by
  rw [metric_apply,metric_apply,P.symm _ z.1.property]
  ring

theorem metric_injective (z : K × N) : Function.Injective (P.metric z) := by
  intro u v h
  have hi := productForm_invertible (P.n_pos _ z.1.property z.2) (fibre_pos (P := P) z)
  apply (split_invertible z).injective
  apply hi.injective
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨w,rfl⟩ := (split_invertible z).surjective w
  exact DFunLike.congr_fun h w

theorem metric_frame (z : K × N) : ∃ b : Basis (Fin (finrank ℝ (ℝ × X))) ℝ (TangentSpace model z),
    ∃ h : 0 < finrank ℝ (ℝ × X), Observer.LorentzFrame (P.metric z).toBilinForm b ⟨0,h⟩ :=
  pulled_frame (P.n_pos _ z.1.property z.2) (fibre_symm (P := P) z) (fibre_pos (P := P) z)
    (split_invertible z)

variable (P) in
/-- The metric in real time and a label chart. -/
def chartForm (a : K × N) (w : ℝ × X) : Form (ℝ × X) :=
  productForm (P.n w.1 ((chartAt X a.2).symm w.2)) (coefficients (chartAt X a.2) (P.γ w.1) w.2)

variable [IsManifold S₃ ∞ N]

theorem metric_chart {a z : K × N} (hz : z ∈ (extChartAt model a).source) (u v : ℝ × X) :
    chartMetric model P.metric a (extChartAt model a z) u v =
      P.chartForm a (back a (extChartAt model a z)) (fderiv ℝ (back a) (extChartAt model a z) u)
        (fderiv ℝ (back a) (extChartAt model a z) v) := by
  have hi := chartD_invertible model hz
  obtain ⟨u,rfl⟩ := hi.surjective u
  obtain ⟨v,rfl⟩ := hi.surjective v
  have hq := label_mem hz
  rw [chartMetric_map model P.metric hz,back_deriv hz,back_deriv hz,back_chart hz,chartForm,coord,
    productForm_apply,coefficients_apply (chart_mem_maximalAtlas a.2) hq,
    (chartAt X a.2).left_inv hq,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply,metric_apply]

theorem metric_entries {a z : K × N} (hz : z ∈ (extChartAt model a).source) {ι : Type*}
    (b : Basis ι ℝ (ℝ × X)) : HasSmoothEntriesAt model b P.metric a z := by
  intro i j
  have hm : coord a z ∈ K.carrier ×ˢ (chartAt X a.2).target :=
    ⟨z.1.property,(chartAt X a.2).map_source (label_mem hz)⟩
  obtain ⟨U₁,f,ho₁,hm₁,hf,he₁⟩ := (P.smooth_n a.2 _ hm).open_extension
  obtain ⟨U₂,h,ho₂,hm₂,hh,he₂⟩ := (P.smooth_γ a.2 _ hm).open_extension
  let B : ℝ × X → Form (ℝ × X) := fun w => productForm (f w) (h w)
  have hB : ContDiffOn ℝ ∞ B (U₁ ∩ U₂) :=
    productForm_smooth (hf.mono inter_subset_left) (hh.mono inter_subset_right)
  have hc := (back_smooth a).contDiffOn (s := back a ⁻¹' (U₁ ∩ U₂))
  have hd (v : ℝ × X) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (back a) y v)
      (back a ⁻¹' (U₁ ∩ U₂)) :=
    ((back_smooth a).fderiv_right (m := ∞) (by simp)).contDiffOn.clm_apply contDiffOn_const
  refine ⟨back a ⁻¹' (U₁ ∩ U₂),
    fun y => B (back a y) (fderiv ℝ (back a) y (b i)) (fderiv ℝ (back a) y (b j)),
    (ho₁.inter ho₂).preimage (back_smooth a).continuous,?_,
    ((hB.comp hc fun _ h => h).clm_apply (hd _)).clm_apply (hd _),?_⟩
  · rw [mem_preimage,back_chart hz]
    exact ⟨hm₁,hm₂⟩
  rintro y ⟨hy,hU⟩
  obtain ⟨w,hw,rfl⟩ := (extChartAt model a).surjOn hy
  dsimp only
  have hs : back a (extChartAt model a w) ∈ Slab.side K.carrier X := by
    rw [back_chart hw]
    exact ⟨w.1.property,mem_univ _⟩
  rw [metric_chart hw]
  have he : B (back a (extChartAt model a w)) =
      P.chartForm a (back a (extChartAt model a w)) :=
    congrArg₂ productForm (he₁ ⟨hs,hU.1⟩) (he₂ ⟨hs,hU.2⟩)
  rw [he]

variable (P) in
theorem lorentzian : IsLorentzian model P.metric :=
  lorentzian_of_points fun z => ⟨metric_symm z,metric_injective z,
    fun _ ha => metric_entries ha _,metric_frame z⟩

end Fields

end Curvature.Showcase.Product
