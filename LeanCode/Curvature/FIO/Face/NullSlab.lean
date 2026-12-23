import Curvature.FIO.Face.Density
import Curvature.Optical.Buffer.Angular.PhaseBox
import Curvature.Optical.NormalizedPhase.CutCharts.Slab

/-!
# The level of an optical face as a short null slab

Lemma `st:fd140-1:chart`, first assertion. On the closed product with metric `-n²dt² + g_t` the
level `H_z` with the chart `Ψ(t,y) = Φ(t,z,y)` and the generator `L = T + N` satisfies
`st:short-null:setting` (1) with constant K. The velocity is `nL` by hypothesis, L is orthogonal to
the level because `g(L,·) = -b du`, and the leaf comparison is the bound on the vectors `(0,v)`.
-/

open Filter Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.FIO.Face

open Angular (Space Sphere)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab)
open Optical.NormalizedPhase.Interval
open Optical.ShortNull (Strip)
open Parabolic (spatialDeriv)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "R₂" => EuclideanSpace ℝ (Fin 2)
local notation "𝓒" => 𝓘(ℝ,ℝ × EuclideanSpace ℝ (Fin 2))

namespace OpticalFace

variable {S K : ℝ} {B : BufferSlab S K} {θ : Sphere} (C : OpticalFace B θ) (z : ℝ) {p : ℝ × R₂}

/-- The metric of the closed product is the metric of the slab. -/
theorem product_metric (p : ℝ × Space) : B.product.metric p = B.slab.metric p := by
  refine ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => ?_
  rw [NormalizedPhase.Product.metric_apply,B.product_n,B.product_h,PhaseSlab.metric_slice]

/-- The point `Ψ(t,y)` of the closed product. The time is projected to `[0,S]`. -/
def point (p : ℝ × R₂) : B.product.domain × Space :=
  (⟨(projIcc 0 S B.pos.le p.1).val,(projIcc 0 S B.pos.le p.1).property⟩,C.x (p.1,(z,p.2)))

theorem incl_point (hp : p ∈ Strip 0 S) : incl (C.point z p) = C.chart z p := by
  refine Prod.ext ?_ rfl
  change (projIcc 0 S B.pos.le p.1).val = p.1
  rw [projIcc_of_mem B.pos.le hp.1]

theorem label_smooth : ContDiff ℝ ∞ fun p : ℝ × R₂ => ((p.1,(z,p.2)) : ℝ × (ℝ × R₂)) :=
  contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)

theorem chart_smooth : ContDiffOn ℝ ∞ (C.chart z) (Strip 0 S) :=
  contDiffOn_fst.prodMk (C.smooth.smooth.comp (label_smooth z).contDiffOn
    fun _ hp => ⟨hp.1,mem_univ _⟩)

theorem point_smooth : ContMDiffOn 𝓒 A ∞ (C.point z) (Strip 0 S) := fun p hp =>
  smooth_into (((C.chart_smooth z).contMDiffOn p hp).congr (fun _ hq => C.incl_point z hq)
    (C.incl_point z hp))

theorem point_extension (hp : p ∈ Strip 0 S) {b : B.product.domain × Space}
    (hb : C.point z p ∈ (extChartAt A b).source) :
    Coarea.ExtendsAt ∞ (Strip 0 S) p (extChartAt A b ∘ C.point z) := by
  obtain ⟨W,f,ho,hw,hf,he⟩ := (C.smooth (p.1,(z,p.2)) ⟨hp.1,mem_univ _⟩).open_extension
  refine chart_extension hp ⟨fun y => (y.1,f (y.1,(z,y.2))),
    (fun y : ℝ × R₂ => ((y.1,(z,y.2)) : ℝ × (ℝ × R₂))) ⁻¹' W,
    ho.preimage (label_smooth z).continuous,hw,contDiff_fst.contDiffOn.prodMk
      (hf.comp (label_smooth z).contDiffOn fun _ h => h),fun y hy => ?_⟩ hb
  rw [Function.comp_apply,C.incl_point z hy.1]
  exact Prod.ext rfl (he ⟨⟨hy.1.1,mem_univ _⟩,hy.2⟩)

/-- The derivative of the chart of a level within the closed strip. -/
theorem chart_deriv (hp : p ∈ Strip 0 S) (s : ℝ) (w : R₂) :
    fderivWithin ℝ (C.chart z) (Strip 0 S) p (s,w) =
      s • (B.slab.n (C.chart z p) • B.phase.L (C.chart z p) θ) +
        (0,spatialDeriv C.x (p.1,(z,p.2)) (0,w)) := by
  have hd := ((C.chart_smooth z).differentiableOn (by simp) p hp).hasFDerivWithinAt
  set F := fderivWithin ℝ (C.chart z) (Strip 0 S) p
  have h1 : F (1,0) = B.slab.n (C.chart z p) • B.phase.L (C.chart z p) θ := by
    have hk : HasDerivWithinAt (fun s => ((s,p.2) : ℝ × R₂)) (1,0) (Icc 0 S) p.1 :=
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).hasDerivWithinAt
    have hc := hd.comp_hasDerivWithinAt (f := fun s => ((s,p.2) : ℝ × R₂)) p.1 hk
      fun s hs => ⟨hs,mem_univ _⟩
    exact (uniqueDiffOn_Icc B.pos p.1 hp.1).eq_deriv _ hc (C.velocity p.1 hp.1 (z,p.2))
  have h2 : F (0,w) = (0,spatialDeriv C.x (p.1,(z,p.2)) (0,w)) := by
    have hk : HasFDerivWithinAt (fun y : R₂ => ((p.1,y) : ℝ × R₂)) (.inr ℝ ℝ R₂) univ p.2 :=
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).hasFDerivWithinAt
    have hc := (hd.comp (f := fun y : R₂ => ((p.1,y) : ℝ × R₂)) (s := univ) p.2 hk
      fun y _ => ⟨hp.1,mem_univ _⟩).hasFDerivAt univ_mem
    have he := ((C.smooth.spatial hp.1).differentiable (by simp) (z,p.2)).hasFDerivAt.comp
      p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z p.2)
    exact DFunLike.congr_fun (hc.unique ((hasFDerivAt_const p.1 p.2).prodMk he)) w
  rw [show ((s,w) : ℝ × R₂) = s • ((1:ℝ),(0:R₂)) + (0,w) by simp,map_add,map_smul,h1,h2]

/-- The phase is constant along the chart, so `du` vanishes on its tangent vectors. -/
theorem du_chart (hp : p ∈ Strip 0 S) (v : ℝ × R₂) :
    diff (Time.Domain.closedInterval B.pos) (B.phase.phase θ) (C.chart z p)
      (fderivWithin ℝ (C.chart z) (Strip 0 S) p v) = 0 := by
  have hu := (Buffer.function_contDiff (PhaseSlab.smooth_phase B.phase (mem_univ θ))
    |>.differentiableOn (by simp)) (C.chart z p) ⟨hp.1,mem_univ _⟩
  have hd := ((C.chart_smooth z).differentiableOn (by simp) p hp).hasFDerivWithinAt
  have hc := hu.hasFDerivWithinAt.comp p hd fun q hq => ⟨hq.1,mem_univ _⟩
  have he : EqOn (fun _ => z) (B.phase.phase θ ∘ C.chart z) (Strip 0 S) :=
    fun q hq => (C.level q.1 hq.1 (z,q.2)).symm
  have h0 := (hasFDerivWithinAt_const (𝕜 := ℝ) z p (Strip 0 S)).congr (fun q hq => (he hq).symm)
    (he hp).symm
  rw [Buffer.diff_space]
  exact DFunLike.congr_fun ((ClosedData.unique B.pos p hp).eq hc h0) v

/-- L is orthogonal to the level. -/
theorem chart_orthogonal (hp : p ∈ Strip 0 S) (v : ℝ × R₂) :
    B.slab.metric (C.chart z p) (B.phase.L (C.chart z p) θ)
      (fderivWithin ℝ (C.chart z) (Strip 0 S) p v) = 0 := by
  have h := C.du_chart z hp v
  rw [PhaseSlab.du_pair B.phase (p := C.chart z p) hp.1 (mem_univ θ),neg_eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_left
    (inv_ne_zero (B.phase.b_pos (p := C.chart z p) hp.1 (mem_univ θ)).ne')

/-- The derivative on the closed product, in the coordinates of the slab. -/
theorem point_deriv (hp : p ∈ Strip 0 S) (v : ℝ × R₂) :
    dι (C.point z p) (mfderivWithin 𝓒 A (C.point z) (Strip 0 S) p v) =
      fderivWithin ℝ (C.chart z) (Strip 0 S) p v := by
  have hu : UniqueMDiffWithinAt 𝓒 (Strip 0 S) p :=
    (ClosedData.unique B.pos p hp).uniqueMDiffWithinAt
  have hs := (C.point_smooth z p hp).mdifferentiableWithinAt (by simp)
  have hc := mfderivWithin_comp p
    ((incl_mdifferentiable (C.point z p)).mdifferentiableAt.mdifferentiableWithinAt (s := univ))
    hs (fun _ _ => mem_univ _) hu
  have he : EqOn (incl ∘ C.point z) (C.chart z) (Strip 0 S) := fun _ hq => C.incl_point z hq
  rw [mfderivWithin_univ,mfderivWithin_congr he (he hp),mfderivWithin_eq_fderivWithin] at hc
  exact (DFunLike.congr_fun hc v).symm

variable (B θ) in
/-- The generator `L = T + N` on the closed product. -/
def generator (q : B.product.domain × Space) : TangentSpace A q :=
  (dι q).inverse (B.phase.L (incl q) θ)

theorem generator_eq (q : B.product.domain × Space) :
    dι q (generator B θ q) = B.phase.L (incl q) θ := (incl_invertible q).self_apply_inverse _

theorem point_velocity (hp : p ∈ Strip 0 S) :
    mfderivWithin 𝓒 A (C.point z) (Strip 0 S) p ((1,0) : ℝ × R₂) =
      lapse A B.product.field B.product.clock (C.point z p) • generator B θ (C.point z p) := by
  refine (incl_invertible _).injective ?_
  rw [C.point_deriv z hp,C.chart_deriv z hp,map_smul,generator_eq,NormalizedPhase.Product.lapse_eq,
    B.product_n,C.incl_point z hp,one_smul]
  have h0 : spatialDeriv C.x (p.1,(z,p.2)) (0,(0:R₂)) = 0 := map_zero _
  rw [h0]
  exact add_zero _

theorem point_orthogonal (hp : p ∈ Strip 0 S) (v : ℝ × R₂) :
    B.product.field (C.point z p) (generator B θ (C.point z p))
      (mfderivWithin 𝓒 A (C.point z) (Strip 0 S) p v) = 0 := by
  rw [NormalizedPhase.Product.field_apply,generator_eq,C.point_deriv z hp,product_metric,
    C.incl_point z hp]
  exact C.chart_orthogonal z hp v

/-- The section metric in the labels `y` is the pull-back `Ψ(t,·)^*g_t`. -/
theorem point_metric (hp : p ∈ Strip 0 S) (v : R₂) :
    B.product.field (C.point z p)
      (mfderivWithin 𝓒 A (C.point z) (Strip 0 S) p ((0,v) : ℝ × R₂))
      (mfderivWithin 𝓒 A (C.point z) (Strip 0 S) p ((0,v) : ℝ × R₂)) =
        pullForm B C.x (p.1,(z,p.2)) (0,v) (0,v) := by
  rw [NormalizedPhase.Product.field_apply,C.point_deriv z hp,C.chart_deriv z hp,zero_smul,zero_add,
    product_metric,C.incl_point z hp,PhaseSlab.metric_slice]
  simp only [mul_zero,zero_add]
  rfl

theorem point_image : C.point z '' Strip 0 S = {q | B.phase.phase θ (incl q) = z} := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    change B.phase.phase θ (incl (C.point z p)) = z
    rw [C.incl_point z hp]
    exact C.level p.1 hp.1 (z,p.2)
  · intro hq
    have ht : q.1.val ∈ Icc 0 S := q.1.property
    have h₁ : (C.labels (incl q)).1 = z := by
      rw [← C.level q.1.val ht (C.labels (incl q))]
      change B.phase.phase θ (q.1.val,C.x (q.1.val,C.labels (q.1.val,q.2))) = z
      rw [C.right q.1.val ht q.2]
      exact hq
    refine ⟨(q.1.val,(C.labels (incl q)).2),⟨ht,mem_univ _⟩,incl_injective ?_⟩
    rw [C.incl_point z ⟨ht,mem_univ _⟩]
    refine Prod.ext rfl ?_
    change C.x (q.1.val,(z,(C.labels (incl q)).2)) = q.2
    rw [← h₁]
    exact C.right q.1.val ht q.2

theorem point_embedding : Topology.IsEmbedding ((Strip 0 S).restrict (C.point z)) := by
  have hc : Continuous fun q : B.product.domain × Space => C.labels (incl q) :=
    C.labels_smooth.smooth.continuousOn.comp_continuous incl_continuous incl_mem
  let f (q : B.product.domain × Space) : Strip 0 S :=
    ⟨(q.1.val,(C.labels (incl q)).2),q.1.property,mem_univ _⟩
  have hf : Continuous f := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_snd.comp hc)) _
  refine Function.LeftInverse.isEmbedding (f := f) ?_ hf (C.point_smooth z).continuousOn.restrict
  rintro ⟨p,hp⟩
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact congrArg (fun y : ℝ × Space => y.1) (C.incl_point z hp)
  · change (C.labels (incl (C.point z p))).2 = p.2
    rw [C.incl_point z hp]
    have h := congrArg (fun y : ℝ × R₂ => y.2) (C.left p.1 hp.1 (z,p.2))
    exact h

/-- **Lemma** `st:fd140-1:chart`, first assertion. The level `H_z` with `Ψ(t,y) = Φ(t,z,y)` is a
short null slab of chart constant K over `[0,S]`. -/
def nullSlab : ShortNull.Slab A B.product.field B.product.clock 0 S K where
  ambient := B.product.ambient
  lt := B.pos
  short := by linarith [B.S_le]
  lapse_le q _ := by
    rw [NormalizedPhase.Product.lapse_eq,B.product_n]
    exact (B.lapse q.1.val q.1.property q.2).2
  one_le := B.one_le_Λ
  carrier := {q | B.phase.phase θ (incl q) = z}
  L := generator B θ
  Ψ := C.point z
  embedding := C.point_embedding z
  image := C.point_image z
  extension _ hp _ hb := C.point_extension z hp hb
  over_time _ hp := congrArg Prod.fst (C.incl_point z hp)
  velocity _ hp := C.point_velocity z hp
  orthogonal _ hp v := C.point_orthogonal z hp v
  bounds p hp v := by
    have h := C.comparable p.1 hp.1 (z,p.2) (0,v)
    rw [zero_pow two_ne_zero,zero_add] at h
    rw [C.point_metric z hp]
    exact h

/-- The level, its chart and its generator in the coordinates of `[0,S] × ℝ³`. -/
theorem nullSlab_data : (∀ q, q ∈ (C.nullSlab z).carrier ↔ B.phase.phase θ (incl q) = z) ∧
    (∀ p ∈ Strip 0 S, incl ((C.nullSlab z).Ψ p) = C.chart z p) ∧
    (∀ q, dι q ((C.nullSlab z).L q) = B.phase.L (incl q) θ) ∧
    ∀ q u v, B.product.field q u v = B.slab.metric (incl q) (dι q u) (dι q v) :=
  ⟨fun _ => Iff.rfl,fun _ hp => C.incl_point z hp,generator_eq,fun _ _ _ => by
    rw [NormalizedPhase.Product.field_apply,product_metric]⟩

/-- The projected derivative along the normalized generator of the null slab is `∇^P_L`. -/
theorem generator_derivative (q : B.product.domain × Space) {r : ℕ}
    (F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) :
    B.phase.DP θ F (incl q) (dι q ((C.nullSlab z).L q)) =
      B.phase.DP θ F (incl q) (B.phase.L (incl q) θ) :=
  congrArg _ (generator_eq q)

end OpticalFace
end Curvature.FIO.Face
