import Curvature.Connection.Connection.Forms
import Curvature.Geometry.NormalLapse.Transport
import Curvature.Geometry.Temporal.Interior.Model
import Curvature.Introduction.Development.Slabs.Basic
import Curvature.Optical.Lapse.Data

/-!
# Normal coordinates of a framed foliation

For `st:fm039-2:graph-connection-bounds` and `st:fm154-4:normal-data`. A normal product `F` over
`[0,s]` with labels in `ℝ³` pulls the lapse, the leaf metrics and a frame back to coordinate
fields on `[0,s] × ℝ³`. The differential of the product takes `(τ,v)` to `τ n T + dF_t(v)`. In
the smooth local extension of the pulled-back metric all coefficients within the closed slab are
ordinary coefficients, so the formulas hold at both caps.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse.Labels

open Atlas (coefficients differential)
open Bel (ChartPoint ChartSpace ChartSmooth)
open Chart (Form Lin christoffel composeGamma curvatureOp)
open Harmonic (X)
open NormalFoliation (space time)
open NormalLapse (Patch Rep leaf)

local notation "S₃" => 𝓘(ℝ,X)

section Identity

/-- The identity chart of the label space. -/
abbrev ident : OpenPartialHomeomorph X X := OpenPartialHomeomorph.refl X

theorem ident_mem : ident ∈ maximalAtlas S₃ ∞ X := by
  rw [ident,← chartAt_self_eq (x := (0:X))]
  exact chart_mem_maximalAtlas _

theorem differential_ident (x : X) (v : TangentSpace S₃ x) :
    differential ident_mem (mem_univ x : x ∈ ident.source) v = v := by
  change mfderiv S₃ S₃ (id : X → X) x v = _
  rw [mfderiv_id]
  rfl

theorem differential_ident_symm (x : X) (v : X) :
    (differential ident_mem (mem_univ x : x ∈ ident.source)).symm v = v :=
  (ContinuousLinearEquiv.symm_apply_eq _).mpr (differential_ident x v).symm

theorem coefficients_ident (B : BilinearField S₃ X) : coefficients ident B = B :=
  Temporal.Interior.coefficients_refl B

end Identity

section Agree

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G]

/-- The derivative within a set is the derivative of a local extension. -/
theorem fderivWithin_agree {f h : E → G} {K W : Set E} {z : E} (hK : UniqueDiffWithinAt ℝ K z)
    (hW : IsOpen W) (hzK : z ∈ K) (hzW : z ∈ W) (he : EqOn f h (K ∩ W))
    (hd : DifferentiableAt ℝ h z) : fderivWithin ℝ f K z = fderiv ℝ h z := by
  have hn : f =ᶠ[𝓝[K] z] h := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hzW)] with y hy hy'
    exact he ⟨hy,hy'⟩
  exact (hd.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hn (he ⟨hzK,hzW⟩)).fderivWithin hK

end Agree

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {F : ℝ × X → M} {s : ℝ}

/-- The differential of the map of the leaf. -/
def slide (I : ModelWithCorners ℝ E H) (F : ℝ × X → M) (z : ChartPoint) :
    X →L[ℝ] TangentSpace I (F z) := mfderiv S₃ I (leaf F z.1) z.2

/-- The differential of the product map. -/
def push (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ) (F : ℝ × X → M)
    (z : ChartPoint) : ChartPoint →ₗ[ℝ] TangentSpace I (F z) where
  toFun u := u.1 • normalVelocity I g t (F z) + slide I F z u.2
  map_add' u v := by
    rw [Prod.fst_add,Prod.snd_add,add_smul,map_add]
    abel
  map_smul' c u := by
    rw [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul,RingHom.id_apply,smul_add,map_smul]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem push_apply (z u : ChartPoint) : push I g t F z u =
    u.1 • normalVelocity I g t (F z) + slide I F z u.2 := rfl

open Classical in
/-- The lapse, the leaf metrics and a frame in normal coordinates. -/
def fields (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ) (F : ℝ × X → M)
    (e : ∀ p : M, Basis (Fin 4) ℝ (TangentSpace I p)) (s : ℝ) : Fields s where
  n z := lapse I g t (F z)
  g z := NormalLapse.Product.G I g F z.1 z.2
  frame z := if h : Function.Bijective (push I g t F z) then
      (e (F z)).map (LinearEquiv.ofBijective _ h).symm
    else finBasisOfFinrankEq ℝ ChartPoint (by simp [ChartPoint])

variable {h₀ : 0 < s} (P : NormalLapse.Product (V := X) I g (Time.Domain.closedInterval h₀) t F)
    {e : ∀ p : M, Basis (Fin 4) ℝ (TangentSpace I p)} {z : ChartPoint}

theorem mem_slab : z ∈ slab s ↔ z.1 ∈ (Time.Domain.closedInterval h₀).carrier :=
  ⟨fun h => h.1,fun h => ⟨h,mem_univ _⟩⟩

include P

theorem push_chart {a : M} (R : Rep I (Time.Domain.closedInterval h₀) F ident a)
    (hz : z ∈ slab s) (hr : z ∈ R.D) (u : ChartPoint) :
    chartD I a (F z) (push I g t F z u) = fderiv ℝ R.f z u := by
  obtain ⟨r,x⟩ := z
  have h₁ := R.time_deriv P hz.1 (mem_univ x) hr
  have h₂ := R.space_deriv P ident_mem hz.1 (mem_univ x) hr u.2
  rw [differential_ident_symm] at h₂
  have hu : u = u.1 • time X + space u.2 := by
    ext <;> simp [time,space]
  rw [push_apply,map_add,map_smul]
  conv_rhs => rw [hu,map_add,map_smul]
  exact congrArg₂ (· + ·) (congrArg (u.1 • ·) h₁.symm) h₂.symm

theorem push_bijective (hz : z ∈ slab s) : Function.Bijective (push I g t F z) := by
  obtain ⟨r,x⟩ := z
  obtain ⟨R,hR⟩ := P.chart ident ident_mem r hz.1 x (mem_univ x) _ (mem_extChartAt_source (F (r,x)))
  have hi := R.invertible (r,x) ⟨⟨hz.1,mem_univ x⟩,hR⟩
  have hc := chartD_invertible I (mem_extChartAt_source (I := I) (F (r,x)))
  have he := push_chart P R hz hR
  constructor
  · intro u v huv
    exact hi.injective ((he u).symm.trans ((congrArg _ huv).trans (he v)))
  · intro w
    obtain ⟨u,hu⟩ := hi.surjective (chartD I (F (r,x)) (F (r,x)) w)
    exact ⟨u,hc.injective ((he u).trans hu)⟩

/-- The coordinate frame is the pull-back of the frame. -/
theorem frame_push (hz : z ∈ slab s) (i : Fin 4) :
    push I g t F z ((fields I g t F e s).e i z) = e (F z) i := by
  rw [Fields.e,fields]
  simp only [dif_pos (push_bijective P hz),Basis.map_apply]
  exact LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (push_bijective P hz)) _

/-- Coordinates in the two frames agree. -/
theorem frame_repr (hz : z ∈ slab s) (u : ChartPoint) (i : Fin 4) :
    ((fields I g t F e s).frame z).repr u i = (e (F z)).repr (push I g t F z u) i := by
  rw [fields]
  simp only [dif_pos (push_bijective P hz),Basis.map_repr,LinearEquiv.trans_apply,
    LinearEquiv.symm_symm]
  rfl

omit [IsManifold I ∞ M] in
theorem push_T (z : ChartPoint) :
    push I g t F z ((fields I g t F e s).T z) = normal I g t (F z) := by
  have hn := (lapse_pos (P.timelike (F z))).ne'
  rw [push_apply,Fields.T,map_zero,add_zero,normalVelocity]
  exact inv_smul_smul₀ hn _

theorem adapted (h : ∀ p, e p 0 = normal I g t p) (hz : z ∈ slab s) :
    (fields I g t F e s).frame z 0 = (fields I g t F e s).T z :=
  (push_bijective P hz).injective ((frame_push P hz 0).trans ((h _).trans (push_T P z).symm))

section Patch

variable (C : Patch I g (Time.Domain.closedInterval h₀) t F ident)

omit P [IsManifold I ∞ M] in
theorem patch_mem (hz : z ∈ slab s) (hw : z ∈ C.W) :
    z ∈ ((Time.Domain.closedInterval h₀).carrier ×ˢ ident.target) ∩ C.W := ⟨⟨hz.1,mem_univ _⟩,hw⟩

omit P [IsManifold I ∞ M] in
theorem patch_n (hz : z ∈ slab s) (hw : z ∈ C.W) : C.n z = lapse I g t (F z) :=
  C.lapse z.1 hz.1 z.2 (mem_univ _) hw

omit P [IsManifold I ∞ M] in
theorem patch_g (hz : z ∈ slab s) (hw : z ∈ C.W) :
    C.h z = NormalLapse.Product.G I g F z.1 z.2 :=
  (C.spatial z.1 hz.1 z.2 (mem_univ _) hw).trans (congrFun (coefficients_ident _) z.2)

omit P [IsManifold I ∞ M] in
theorem metric_patch (hz : z ∈ slab s) (hw : z ∈ C.W) :
    (fields I g t F e s).metric z = C.B z := by
  obtain ⟨r,x⟩ := z
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [Fields.metric_apply,C.block.block _ hw,patch_n C hz hw,patch_g C hz hw]
  rfl

omit P in
theorem exists_patch (P : NormalLapse.Product (V := X) I g (Time.Domain.closedInterval h₀) t F)
    (hz : z ∈ slab s) :
    ∃ C : Patch I g (Time.Domain.closedInterval h₀) t F ident, z ∈ C.W :=
  P.patch ident_mem hz.1 (mem_univ z.2)

omit P [IsManifold I ∞ M] in
theorem patch_point (hz : z ∈ slab s) (hw : z ∈ C.W) : C.R.f z = extChartAt I C.a (F z) :=
  C.R.agrees z.1 hz.1 z.2 (mem_univ _) (C.sub hw)

omit P [IsManifold I ∞ M] in
theorem patch_metric (hz : z ∈ slab s) (hw : z ∈ C.W) :
    MetricRepresentative I g C.a (F z) C.A C.U := C.metric z.1 hz.1 z.2 (mem_univ _) hw

omit P in
theorem push_eval (P : NormalLapse.Product (V := X) I g (Time.Domain.closedInterval h₀) t F)
    (hz : z ∈ slab s) (hw : z ∈ C.W) (u : ChartPoint) :
    chartD I C.a (F z) (push I g t F z u) = fderiv ℝ C.R.f z u :=
  push_chart P C.R hz (C.sub hw) u

/-- The coordinate metric is the pull-back of the metric. -/
theorem metric_push (hz : z ∈ slab s) (u v : ChartPoint) :
    (fields I g t F e s).metric z u v = g (F z) (push I g t F z u) (push I g t F z v) := by
  obtain ⟨C,hw⟩ := exists_patch P hz
  have hm := patch_metric C hz hw
  rw [metric_patch C hz hw,C.pull.metric z (patch_mem C hz hw),← push_eval C P hz hw,
    ← push_eval C P hz hw,patch_point C hz hw]
  exact hm.eval hm.source hm.mem _ _

omit P [IsManifold I ∞ M] in
theorem Γ_patch (hz : z ∈ slab s) (hw : z ∈ C.W) :
    (fields I g t F e s).Γ z = christoffel C.B z := by
  have hd := fderivWithin_agree (ClosedData.unique h₀ z hz) C.block.isOpen hz hw
    (fun y hy => metric_patch (e := e) C hy.1 hy.2)
    ((C.block.ambient.smooth.contDiffAt (C.block.isOpen.mem_nhds hw)).differentiableAt (by simp))
  rw [Fields.Γ,hd,metric_patch C hz hw]
  rfl

omit P [IsManifold I ∞ M] in
theorem curvature_patch (hz : z ∈ slab s) (hw : z ∈ C.W) :
    (fields I g t F e s).curvature z = curvatureOp (christoffel C.B) z := by
  have hd := fderivWithin_agree (ClosedData.unique h₀ z hz) C.block.isOpen hz hw
    (fun y hy => Γ_patch (e := e) C hy.1 hy.2)
    ((C.block.ambient.smooth_christoffel.contDiffAt (C.block.isOpen.mem_nhds hw)).differentiableAt
      (by simp))
  rw [Fields.curvature,hd,Γ_patch C hz hw]
  rfl

end Patch

/-- The coordinate curvature is the curvature of the metric on pushed vectors. -/
theorem four_push (hz : z ∈ slab s) (u v w y : ChartPoint) :
    (fields I g t F e s).four z u v w y = P.metric.toSmoothMetric.four (F z)
      (push I g t F z u) (push I g t F z v) (push I g t F z w) (push I g t F z y) := by
  obtain ⟨C,hw⟩ := exists_patch P hz
  have hm := patch_metric C hz hw
  have hq := patch_mem C hz hw
  rw [Fields.four,metric_patch C hz hw,curvature_patch C hz hw,C.pull.metric z hq,
    C.pull.curvatureOp_map hq,SmoothMetric.lower_mixed,← hm.eval hm.source hm.mem,
    P.metric.toSmoothMetric.mixed_eq P.atlas hm]
  simp only [push_eval C P hz hw,patch_point C hz hw]

end Curvature.Optical.Lapse.Labels
