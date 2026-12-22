import Curvature.Geometry.MetricDefinitions.Core
import Curvature.LinearAlgebra.Diagonal
import Curvature.Optical.NormalizedPhase.Manifold.Inclusion
import Curvature.Optical.NormalizedPhase.Velocity

/-!
# The Lorentz metric on the product manifold

For Lemma `st:fd119-1:slab`. The metric `-n²dt² + g` is pulled back to the manifold
`I × ℝ³` by the inclusion. Its entries in a product chart are the coefficients on the slab
after an affine change of the time variable, so the local extensions are those of n and g.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.NormalizedPhase

open Angular (Space)
open NormalData (Event)
open Chart (Form Lin)
open Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Interval.model
local notation "𝓔" => 𝓘(ℝ,Event)

theorem contDiff_productForm :
    ContDiff ℝ ∞ (fun z : ℝ × Form Space => ClosedData.productForm z.1 z.2) :=
  ((contDiff_fst.pow 2).neg.smul contDiff_const).add
    (contDiff_const.clm_comp (contDiff_snd.clm_comp contDiff_const))

/-- The two blocks of the product form give a Lorentz frame with first vector `n⁻¹∂_t`. -/
theorem product_frame {n : ℝ} {h : Form Space} (hn : 0 < n) (hs : ∀ v w, h v w = h w v)
    (hp : ∀ v, v ≠ 0 → 0 < h v v) : ∃ b : Basis (Fin (1+3)) ℝ Event,
      Observer.LorentzFrame (ClosedData.productForm n h).toBilinForm b 0 := by
  obtain ⟨c,hc⟩ := exists_ortho_frame (B := h.toBilinForm) hs hp
    (finrank_euclideanSpace_fin : finrank ℝ Space = 3)
  let a := (Basis.singleton (Fin 1) ℝ).unitsSMul
    (fun _ => Units.mk0 n⁻¹ (inv_ne_zero hn.ne'))
  have ha (i : Fin 1) : a i = n⁻¹ := by
    rw [show a = _ from rfl,Basis.unitsSMul_apply,Basis.singleton_apply]
    exact mul_one _
  refine ⟨(a.prod c).reindex finSumFinEquiv,fun i j => ?_⟩
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  have h0 : (0 : Fin (1+3)) = finSumFinEquiv (Sum.inl 0) := rfl
  rw [Basis.reindex_apply,Basis.reindex_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply,
    Basis.prod_apply,Basis.prod_apply,h0]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  change ClosedData.productForm n h _ _ = _
  rw [ClosedData.productForm_apply]
  rcases i with i | i <;> rcases j with j | j
  · simp [ha,Subsingleton.elim i j,Subsingleton.elim j (0 : Fin 1)]
    field_simp
  · simp
  · simp
  · have he : h (c i) (c j) = if i = j then 1 else 0 := hc i j
    simp [he]

namespace Product

variable {τ m : ℝ} {I : Set ℝ} (P : Product τ m I)

/-- The interval of the product as a clock interval. -/
def domain : Time.Domain where
  carrier := I
  connected := P.window.interval
  proper := P.window.nontrivial.exists_lt

theorem smooth_metric_ext : Slab.Smooth I P.metric :=
  smooth_postcomp (f := fun p => (P.n p,P.h p))
    (a := fun z : ℝ × Form Space => ClosedData.productForm z.1 z.2)
    (smooth_pair P.smooth_n P.smooth_h_ext) isOpen_univ (fun _ _ => mem_univ _)
    contDiff_productForm.contDiffOn

/-- The spacetime metric on the product manifold. -/
def field : BilinearField A (P.domain × Space) :=
  inducedField A 𝓔 incl (fun p : Event => P.metric p)

variable {P} {q : P.domain × Space}

theorem field_apply (u v : TangentSpace A q) :
    P.field q u v = P.metric (incl q) (dι q u) (dι q v) := rfl

theorem field_chart {a : P.domain × Space} (hq : q ∈ (extChartAt A a).source) (u v : Event) :
    chartMetric A P.field a (extChartAt A a q) u v =
      P.metric (bwd a (extChartAt A a q)) (fderiv ℝ (bwd a) (extChartAt A a q) u)
        (fderiv ℝ (bwd a) (extChartAt A a q) v) := by
  have hi := chartD_invertible A hq
  obtain ⟨x,rfl⟩ := hi.surjective u
  obtain ⟨y,rfl⟩ := hi.surjective v
  rw [chartMetric_map A P.field hq,field_apply,bwd_chart hq,incl_deriv hq]
  rfl

theorem field_entries {a : P.domain × Space} (hq : q ∈ (extChartAt A a).source) {ι : Type*}
    (b : Basis ι ℝ Event) : HasSmoothEntriesAt A b P.field a q := by
  intro i j
  obtain ⟨f,U,ho,hu,hf,he⟩ := extension P.smooth_metric_ext hq
  have hc := (bwd_smooth a).contDiffOn (s := bwd a ⁻¹' U)
  have hd (v : Event) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (bwd a) y v) (bwd a ⁻¹' U) :=
    ((bwd_smooth a).fderiv_right (m := ∞) (by simp)).contDiffOn.clm_apply contDiffOn_const
  refine ⟨bwd a ⁻¹' U,fun y => f (bwd a y) (fderiv ℝ (bwd a) y (b i)) (fderiv ℝ (bwd a) y (b j)),
    ho.preimage (bwd_smooth a).continuous,hu,
    ((hf.comp hc fun _ h => h).clm_apply (hd _)).clm_apply (hd _),?_⟩
  rintro y ⟨hy,hU⟩
  obtain ⟨z,hz,rfl⟩ := (extChartAt A a).surjOn hy
  dsimp only
  rw [field_chart hz,he ⟨?_,hU⟩]
  rw [bwd_chart hz]
  exact incl_mem z

theorem field_frame (q : P.domain × Space) :
    ∃ b : Basis (Fin (1+3)) ℝ (TangentSpace A q),
      Observer.LorentzFrame (P.field q).toBilinForm b 0 := by
  have hq := incl_mem q
  obtain ⟨b,hb⟩ := product_frame (P.n_pos hq) (P.h_symm hq) (P.h_pos hq)
  obtain ⟨e,he⟩ := incl_invertible q
  refine ⟨b.map e.symm.toLinearEquiv,fun i j => ?_⟩
  rw [← hb i j]
  change P.metric (incl q) (dι q (e.symm (b i))) (dι q (e.symm (b j))) = P.metric (incl q) _ _
  rw [← he]
  exact congrArg₂ (fun u v => P.metric (incl q) u v) (e.apply_symm_apply _) (e.apply_symm_apply _)

theorem lorentzian : IsLorentzian A P.field := by
  have hd : finrank ℝ Event = 1+3 := by
    rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin]
  refine ⟨⟨fun q u v => P.metric_symm (incl_mem q) _ _,fun q u v huv => ?_,
    fun q a hq => field_entries hq _⟩,by rw [hd]; norm_num,fun q => ?_⟩
  · apply (incl_invertible q).injective
    apply (P.metric_invertible (incl_mem q)).injective
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨w,rfl⟩ := (incl_invertible q).surjective w
    exact DFunLike.congr_fun huv w
  · obtain ⟨b,hb⟩ := P.field_frame q
    refine ⟨b.reindex (finCongr hd.symm),fun i j => ?_⟩
    have h0 : (finCongr hd.symm).symm i = 0 ↔ i = ⟨0,by rw [hd]; norm_num⟩ :=
      Equiv.symm_apply_eq _
    rw [Basis.reindex_apply,Basis.reindex_apply,hb]
    simp only [EmbeddingLike.apply_eq_iff_eq,h0]

end Product

end Curvature.Optical.NormalizedPhase
